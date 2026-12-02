import DAGData

namespace C7DAG

set_option maxRecDepth 20000

def opAt (i : Nat) : Op := ops.getD i .base
def infoAt (i : Nat) : Info := infos.getD i default
def value (i a : Nat) : Nat := (infoAt i).sizes.getD a 0
def tokenWeight (x : Nat) : Nat := tokenWeights.getD x 0
def tokenWidth (x : Nat) : Nat := tokenWidths.getD x 0
def apart (x y : Nat) : Bool := (edgeMasks.getD x 0).testBit y
def cross (u v : Nat) : Bool := (templateEdgeMasks.getD u 0).testBit v
def widths : Array Nat := #[40,80,55,40,80,55,175,40,80,55]

def ruleValue (rule : Array (List Nat)) (ids : List Nat) (a : Nat) : Nat :=
  ((rule.getD a []).map (fun w =>
    (ids.zipIdx.map (fun (id,k) => value id (field w k))).prod)).sum

def side (l : Nat) (flat : Bool) : Nat × Nat :=
  if flat then flatSides.getD ((infoAt l).width / 5) (0,0) else
    let far := value l 2 + value l 3
    (value l 1 + far,far)

def modeOK (l : Nat) (flat : Bool) : Bool :=
  !flat || ((infoAt l).ordinary && (infoAt l).width % 5 == 0 &&
    2 ≤ (infoAt l).width / 5 && (infoAt l).width / 5 < flatSides.size)

def eachLabel (f : Nat → Nat) : Array Nat := ((List.range 7).map f).toArray

def productInfo (l r : Nat) (ordinary : Bool) (f : Nat → Nat) : Info :=
  ⟨(infoAt l).width + (infoAt r).width, 2 + 2*(264*l+r), ordinary, eachLabel f⟩

def expectedInfo : Op → Info
  | .base => ⟨5,0,true,seedSizes⟩
  | .flip j => ⟨(infoAt j).width, (infoAt j).frame ^^^ 1, (infoAt j).ordinary,
                 eachLabel (fun a => value j (swapLabel a))⟩
  | .product l r => productInfo l r ((infoAt l).ordinary && (infoAt r).ordinary)
                      (ruleValue S2a [l,r])
  | .hetero l r s hf vf =>
      let (jh,qh) := side l hf
      let (jv,qv) := side l vf
      productInfo l r false (fun a => match a with
        | 1 => value s 1 * value r 1 + qh * value r 3 + qv * value r 2
        | 2 => value s 2 * value r 1 + (jh-qh) * value r 3
        | 3 => value s 3 * value r 1 + (jv-qv) * value r 2
        | a => ruleValue S2a [l,r] a)

def inputsOK (i : Nat) : Op → Bool
  | .base => true
  | .flip j => j < i
  | .product l r => l < i && r < i
  | .hetero l r s hf vf =>
      l < i && r < i && s < i && (infoAt s).frame == (infoAt l).frame &&
      (infoAt s).width == (infoAt l).width && modeOK l hf && modeOK l vf &&
      (side l hf).2 ≤ (side l hf).1 && (side l vf).2 ≤ (side l vf).1

def nodeOK (i : Nat) : Bool :=
  inputsOK i (opAt i) && infoAt i == expectedInfo (opAt i)

def nodeSep : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1,i,a,j,b =>
    related a b &&
    (i == j || ((infoAt i).width == (infoAt j).width &&
       (infoAt i).frame == (infoAt j).frame &&
       (isProtected a || isProtected b ||
         match opAt i, opAt j with
         | .flip s,.flip t => nodeSep fuel s (swapLabel a) t (swapLabel b)
         | x,y => match aux x,aux y with
           | some (l,r,s,h,v),some (l',r',t,h',v') =>
               l == l' && r == r' &&
               (!((a == 1 && b == 2) || (a == 2 && b == 1)) || h == h') &&
               (!((a == 1 && b == 3) || (a == 3 && b == 1)) || v == v') &&
               nodeSep fuel s a t b
           | _, _ => false)))

def repOf (x : Nat) : List Nat := representations.getD (tokens.getD x (0,0)).1 []
def labelOf (x : Nat) : Nat := (tokens.getD x (0,0)).2

def computedApart (x y : Nat) : Bool :=
  let u := repOf x
  let v := repOf y
  let a := labelOf x
  let b := labelOf y
  if u == v then related a b else
  match u,v with
  | [i],[j] => nodeSep 265 i a j b
  | _,_ => false

def repWidth (ids : List Nat) : Nat := (ids.map (fun i => (infoAt i).width)).sum
def repWeight (ids : List Nat) (a : Nat) : Nat :=
  match ids with
  | [i] => value i a
  | [i,j,k] => ruleValue S3b [i,j,k] a
  | _ => 0

def repOK (xs : List Nat) : Bool :=
  xs.all (· < ops.size) &&
  (xs.length == 1 || (xs.map (fun i => (infoAt i).width)) == [40,80,55])

def tokenOK (x : Nat) : Bool :=
  let p := tokens.getD x (0,0)
  p.1 < representations.size && p.2 < 7 && tokenWeight x > 0 &&
    tokenWidth x == repWidth (repOf x) && tokenWeight x == repWeight (repOf x) p.2

def localRuleSep (arity x y : Nat) : Bool :=
  (List.range arity).any fun c => related (field x c) (field y c)

def ruleOK (rule : Array (List Nat)) (arity : Nat) : Bool :=
  rule.size == 7 && (List.range 7).all (fun a =>
    let words := rule.getD a []
    decide words.Nodup && words.all (fun u =>
      (u >>> (7*arity)) == 0 && (List.range arity).all (fun k => field u k < 7) &&
      words.all (fun v => u == v || localRuleSep arity u v) &&
      (List.range 7).all (fun b => !(related a b) ||
        (rule.getD b []).all (fun v => localRuleSep arity u v))))

def tailPort (t c : Nat) : Nat := field (tailTriples.getD t 0) c
def tailSep (s t : Nat) : Bool :=
  (List.range 3).any (fun k => apart (tailPort s k) (tailPort t k))
def templateChildren (u : Nat) : List Nat := templates.getD u []
def computedCross (u v : Nat) : Bool :=
  (templateChildren u).all (fun s => (templateChildren v).all (fun t => tailSep s t))
def templateOK (u : Nat) : Bool :=
  let xs := templateChildren u
  !xs.isEmpty && decide xs.Nodup &&
    xs.all (fun s => s < tailTriples.size && xs.all (fun t => s == t || tailSep s t))

def tailOK (t : Nat) : Bool :=
  (List.range 3).all (fun c => tailPort t c < tokens.size &&
    tokenWidth (tailPort t c) == widths.getD (7+c) 0)

def parentAt (i : Nat) : Nat := parents[i]?.getD 0
def children (i : Nat) : List Nat := templateChildren (field (parentAt i) 7)
def wordPort (i t c : Nat) : Nat := if c < 7 then field (parentAt i) c else tailPort t (c-7)

def slotRelation (c a b : Nat) : Bool := if c < 7 then apart a b else cross a b
def unionMask {α} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x::ys => f x ||| unionMask ys f

def chosen (p : Nat) (c : Col) : Cell :=
  (c.cells.find? (fun e => e.token == field p c.slot)).getD default

def columnOK (c : Col) : Bool :=
  c.slot < 8 && c.cells.all (fun a =>
    c.cells.all (fun b => a.token == b.token || (a.mask &&& b.mask) == 0) &&
    a.hits == unionMask c.cells (fun b =>
      if slotRelation c.slot a.token b.token then b.mask else 0) &&
    (if c.slot < 7 then a.token < tokens.size && tokenWidth a.token == widths.getD c.slot 0
     else a.token < templates.size))

def rowOK (n i p : Nat) : Bool :=
  columns.all (fun c => (chosen p c).mask.testBit i) &&
  (2^i ||| unionMask columns (fun c => (chosen p c).hits)) == (2^n-1)

def allRows (f : Nat → Nat → Bool) (offset : Nat) : List Nat → Bool
  | [] => true
  | x::xs => f offset x && allRows f (offset+1) xs

def prefixWeight (p : Nat) : Nat :=
  ((List.range 7).map (fun k => tokenWeight (field p k))).prod
def tailWeight (t : Nat) : Nat :=
  ((List.range 3).map (fun k => tokenWeight (tailPort t k))).prod
def templateWeight (u : Nat) : Nat := ((templateChildren u).map tailWeight).sum
def rowVolume (p : Nat) : Nat := prefixWeight p * templateWeight (field p 7)
def mass : Nat := (parents.map rowVolume).sum
def rectCount : Nat := (parents.map (fun p => (templateChildren (field p 7)).length)).sum

end C7DAG
