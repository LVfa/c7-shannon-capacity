# 七环 700 维零错误码的 Lean 4 核验

本目录核验 LVfa 发布的 **2026 年 11 月 28 日 700 维证书**。基线提交为 `49bbfc1cb79f2ab570b1b6644fefd1facd610851`。核验使用公开仓库的 360 位整数、七族种子、侧码、十维交换和终端矩形。103 个 Lean 源模块位于 `src/`。[公开证书](https://github.com/LVfa/c7-shannon-capacity/tree/49bbfc1cb79f2ab570b1b6644fefd1facd610851) · [原文与整数](https://github.com/LVfa/c7-shannon-capacity/blob/49bbfc1cb79f2ab570b1b6644fefd1facd610851/data/claim.json) · [English quick start](README.en.md)

## 已证明的命题

`C7.publishedCode700 : C7.CodeAt 700 C7.M` 没有前提。`CodeAt` 给出从 `Fin M` 到 `Fin 700 → Fin 7` 的编码。两个不同指标所对应的词，至少在一个实际坐标上的循环距离为 2 或 3。由此得到一个大小恰为 $M$ 的独立集。`C7.actualEncoder` 还直接给出单射。`C7.publishedIndependentSet` 把基数和独立性表述为 mathlib 的 `IsNIndepSet`。[有限码主定理](src/CertificateCore.lean) · [标准图论陈述](src/Certificate.lean)

定义 `q = 3258840740007218172580904627979`。整数定理 `floor30Bracket` 在 Lean 内核中证明
$$
 q^{700} < M(10^{30})^{700} < (q+1)^{700}.
$$
实数定理 `scaledRoot_floor` 证明 $\lfloor 10^{30} M^{1/700}\rfloor=q$。对于七环所有正次强积幂的独立数，主定理给出
$$
 3.258840740007218172580904627979 < M^{1/700} \leq \Theta(C_7).
$$
`C7.sevenCycleSupremum` 的陈述显式使用 mathlib 的 `SimpleGraph.cycleGraph 7`、各强积幂的 `indepNum` 以及全部正整数幂的实数上确界。[精确整数](src/Arithmetic.lean) · [图和上确界定义](src/GraphCapacity.lean)

Coordinated Edits 的固定证书给出另一个 360 位整数 $M_{\mathrm{CE}}$。程序证明 $M_{\mathrm{CE}}<M$，并证明其精确 700 次根及表内向下截断值 `3.258840600867091819` 都严格小于本构造的速率。该整数、两端截断以及实际码数分别见 `sameLengthOrdering`、`edits18Bracket`、`rootRate_beats_edits` 和 `publishedCode700`。结论是对两份具体构造的比较，七环容量的精确值仍开放。[对照见证](https://github.com/k4its1t/c7-shannon-capacity-certificates/blob/3f675ffc63f3d9f6189dbca61c8e7cc9d8c0002a/coordinated-edits/witness.json)

## 复跑

Python 3.10+ 只编排命令、检查来源。有固定 Lean 4.32.2 工具链后，**有限码、表值整数比较及 30 位截断的两个严格整数不等式可完全离线核验**，只需 Lean 标准发行版。先在仓库根目录执行 `cd lean`，再运行以下命令。

```sh
(cd .. && sha256sum -c SHA256SUMS)
python3 -I -B tools/check_sources.py
python3 -I -B replay.py --core --build-dir ../../c7-core-build
```

完整实数与标准图论表述使用 mathlib 提交 `905b95818eb32af7874a58b427f50c1711a5e96c`。以下命令在 `lean/` 中运行，将 mathlib 放到本仓库旁。已有该固定版本和相应缓存时，将最后一行的 `--mathlib` 指向其检出目录即可。elan 读取本目录的 `lean-toolchain`。也可用 `--lean /path/to/lean` 选择已安装的二进制。运行编译脚本前需确认 `lean --version` 显示 4.32.2。

```sh
git clone --depth 1 --branch v4.32.2 https://github.com/leanprover-community/mathlib4.git ../../mathlib-c7
(cd ../../mathlib-c7 && lake exe cache get Mathlib/Analysis/SpecialFunctions/Pow/Real.lean Mathlib/Combinatorics/SimpleGraph/Clique.lean Mathlib/Combinatorics/SimpleGraph/CycleGraph.lean)
python3 -I -B replay.py --mathlib ../../mathlib-c7 --build-dir ../../c7-lean-build
```

脚本检查工具链版本与 mathlib 提交，按 import 顺序串行构建。指定的构建目录应为空。源包没有预编译的本项目证明。完整路径的 `FinalAudit.lean` 打印定理、检查可达公理白名单，并要求五个整数比较定理的公理集合为空。原始 Python 检查器的两套输出见[核验结果](../results/verification.json)。[审计入口](src/FinalAudit.lean) · [完整复跑日志](evidence/lean-full.log) · [来源转录日志](evidence/source-replay.txt)

## 从物理词到 700 维

| 层次 | Lean 所检查的对象 |
| --- | --- |
| 五维种子 | 从五个七进制数位还原物理词，检验 7 个标签族及额外的 $Z$ 族的内部独立性和所用跨族分离。七个主基数是 359、322、19、26、8、8、8。遮罩的每个位都联系到实际坐标上的混淆谓词。 |
| 侧码 | 十维交换结果有 134,753 个词，恰有 27,512 个避开中性闭邻域。证明还逐点说明它等于原始七块经 272 次删除、272 次插入后的集合。块数 3 至 9 的七份码表均从实际五维词、奇偶邻域和分离见证计数。 |
| 物理子树 | 264 条结点指令产生 49 种实现、87 种块。Lean 在实际有序子坐标上证明同一实现、相同框架的保护标签，以及递归纤维间的分离。证书标记为真的 496 个有向端口关系全部得到物理证明。25 处使用外接侧码的操作数均有各自的近、远计数定理。 |
| 矩形 | 2,401 个父项、11 个模板、72 个尾三元组给出 22,001 个矩形。`rectanglesSeparated` 覆盖全部 242,011,000 个无序矩形对，逐对保证存在同一物理块位置的分离见证。分组证明使用经核对的列位集与尾三元组，只处理证书中实际出现的行。 |
| 基数与容量 | 精确物理枚举在不展开超大码的情况下证明乘积与互斥并的计数。Lean 把实际行的体积和与公开 $M$ 等同，用 700 维码的单射及可区分性推得上确界下界。 |

证明入口依次可读 [GeoPhysical](src/GeoPhysical.lean)、[TenOrigin](src/TenOrigin.lean)、[ConcreteParity](src/ConcreteParity.lean)、[PhysicalProduct](src/PhysicalProduct.lean)、[PhysicalCount](src/PhysicalCount.lean)、[DAGCertified](src/DAGCertified.lean)、[AssembleActual](src/AssembleActual.lean) 和 [Certificate](src/Certificate.lean)。

## 核验与信任边界

- 数字、坐标、位集和规则的有限计算使用 Lean 内核约简，包括 `decide +kernel`。生成的索引、位掩码和中间计数只是待检数据。Lean 证明将它们联系到物理词、集合、乘积和可区分坐标。
- 此项证明没有使用 `native_decide`、编译器真实性公理、`sorry` 或项目新增公理。主要图论结果的传递依赖是 Lean 标准基础中的 `propext`、`Classical.choice`、`Quot.sound`。五个纯整数比较的依赖列表为空。
- 文件读取、解压、Git 哈希、SHA-256 及 JSON 到 Lean 的转录在 Lean 外。`tools/check_sources.py` 用固定原始字节重建 70 份源文件并与仓库中的源码逐字节比较，另外直接核对五个整数或截断分子。可以替换生成器重新检查。无论使用哪个生成器，目标结论都必须由 Lean 从具体数据证明。Coordinated Edits 的固定见证由上游脚本只读复核；Lean 比较该证书的整数，未另行形式化它的码。
- 完整复跑使用固定 mathlib 的公开缓存和官方 Lean 标准库。独立执行的 `leanchecker` 复验目标模块时仍使用同一个 Lean 内核。本目录保留编译、公理审计、整数比较和来源核查的实录。论文没有宣称五维有 368 个词或改进了 Lovász 上界。

在完成构建后运行 `python3 -I -B controls/replay_control.py ../../c7-lean-build` 可检查单坐标负对照。真实词 45 与 137 可区分，把 45 的第三个数位从 0 改为 1 得到 94 后，两词的五个循环距离变为 (1,1,1,0,0)。Lean 拒绝改动后的直接分离断言和位集断言。[对照实录](evidence/physical-control.txt) · [主要定理的完整签名](THEOREMS.md)

原始构造依赖 Polak–Schrijver、Itty 等、Gao、Buys–Polak–Zuiddam、Tandon 与 Inan 的工作。递归树及 700 维公开证书归属原发布。BPZ 数据保留 Apache-2.0，Inan 的相关输入保留 CC BY 4.0。逐项授权与修改说明见 [LICENSE.md](LICENSE.md) 和[原始数据来源说明](../FOUNDATION.md)。
