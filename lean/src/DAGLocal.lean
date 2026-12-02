import DAGCheck

/- Each closed finite equality below uses Lean's kernel evaluator. The tables in
DAGData are suggestions only for node metadata, token sizes, separation bitsets
and column incidence. Their corresponding checks constrain these suggestions. -/
namespace C7DAG
set_option maxHeartbeats 0
set_option maxRecDepth 100000

#time theorem table_shape :
    ops.size = 264 ∧ infos.size = 264 ∧ representations.size = 49 ∧ tokens.size = 87 ∧
    edgeMasks.size = 87 ∧ tokenWidths.size = 87 ∧ tokenWeights.size = 87 ∧
    tailTriples.size = 72 ∧ templates.size = 11 ∧ templateEdgeMasks.size = 11 ∧
    (columns.map Col.slot) = List.range 8 ∧ parents.length = 2401 ∧ widths.toList.sum = 700 :=
  by decide +kernel

#time theorem binary_rule_checked : ruleOK S2a 2 = true := by decide +kernel
#time theorem ternary_rule_checked : ruleOK S3b 3 = true := by decide +kernel

#time theorem all_nodes_checked : (List.range ops.size).all nodeOK = true := by decide +kernel
#time theorem all_representations_checked : representations.toList.all repOK = true := by decide +kernel
#time theorem all_tokens_checked : (List.range tokens.size).all tokenOK = true := by decide +kernel
#time theorem all_token_edges_checked :
    (List.range tokens.size).all (fun x => (List.range tokens.size).all
      (fun y => apart x y == computedApart x y)) = true := by decide +kernel

#time theorem all_tails_checked : (List.range tailTriples.size).all tailOK = true := by decide +kernel
#time theorem all_templates_checked : (List.range templates.size).all templateOK = true := by decide +kernel
#time theorem all_cross_edges_checked :
    (List.range templates.size).all (fun u => (List.range templates.size).all
      (fun v => cross u v == computedCross u v)) = true := by decide +kernel

#time theorem all_columns_checked : columns.all columnOK = true := by decide +kernel

end C7DAG
