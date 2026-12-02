# 七环零错误香农容量的一个 700 维下界

**LVfa · 2026 年 11 月 28 日** · [中文预印本](paper/c7-capacity-zh.pdf) · [English preprint](paper/c7-capacity-en.pdf) · [English README](README.md) · [Lean 核验](lean/README.md)

700 维七环强积中存在一个基数为 $M$ 的独立集，因此

$$
\Theta(C_7)\geq M^{1/700}>3.258840740007218172580904627979.
$$

构造有 22,001 个非空直积矩形。360 位精确整数及两份同维公开对照整数均载于 [claim.json](data/claim.json)。小数下端向下截断至 30 位。本文未得到五维 368 词见证。Lovász 上界约为 3.3176672074，精确容量仍开放。

## Lean 4 核验

Lean 4.32.2 从公开坐标和矩形证书证明了无前提定理 `C7.publishedCode700 : C7.CodeAt 700 C7.M`。不同索引对应的词至少有一个实际坐标可区分。`C7.sevenCycleSupremum` 将该码接到 mathlib 的标准七环和所有正次强积幂的容量上确界。核验还覆盖本构造速率的 30 位向下截断和相对于 Coordinated Edits 完整整数的严格改进。[复跑说明](lean/README.md) · [定理签名](lean/THEOREMS.md) · [公理审计](lean/evidence/theorem-audit.txt)

在仓库根目录运行以下命令。有限码核验只需 Python 3.10+ 和固定的 Lean 工具链，可离线完成。

```sh
cd lean
python3 -I -B tools/check_sources.py
python3 -I -B replay.py --core --build-dir ../../c7-core-build
```

## Python 离线复跑

在本目录运行以下命令。数学检查只用 Python 3.10 或更新版的标准库。

```sh
sha256sum -c SHA256SUMS
python3 -I -B scripts/verify.py
python3 -I -B scripts/crosscheck.py
```

两个程序共用基础模块，从五维实际坐标重建七族，检查 272 次十维交换和八种块数的侧码及其邻域计数，并独立重算 Inan 的公开整数。两个外层检查器各自实现递归集合分离、码数计算和矩形对覆盖。

| 检查方式 | 全部 242,011,000 对的划分 |
| --- | --- |
| 父记录与尾模板 | 前缀分离 241,631,680 对，同父尾段分离 131,908 对，异父尾段分离 247,412 对 |
| 展开全部 22,001 行 | 同一实现分离 239,887,123 对，共用有序结构分离 1,839,622 对，递归纤维分离 284,255 对 |

分组路径只需核对 923 对不同的例外尾三元组。两者均验证严格的整数根区间及三份 700 维整数的顺序，第二个程序还独立二分求根。完整预期输出见 [verification.json](results/verification.json)。

## 来源、差异和复核范围

Polak–Schrijver 给出五维主码，Itty 等给出十维构造。本文继承 Gao 的递归构件、BPZ 的增强基底与 S3b、K4a 规则，以及 Tandon 的异质乘积。Inan 提供 272 次交换及各宽度的侧码表。本文给出展开终端矩形上的物理子树选择及完整兼容性证书。BPZ 的 Lean 形式化覆盖其公开基础构件。本仓库也提供完整 700 维构造与容量下界的 Lean 证明。[基础数据说明](FOUNDATION.md) · [论文引文](paper/references.tex)

| 同为 700 维的构造 | 700 次根向下截断 18 位 |
| --- | ---: |
| Emirhan Inan | 3.258840587664197635 |
| 公开预印本 *Coordinated Edits of Rectangle Codes* | 3.258840600867091819 |
| LVfa | **3.258840740007218172** |

从 Inan 的 Zenodo v1 存档和固定 GitHub 版本取出的 `c7/certificate.txt` 逐字节相同。该文件 SHA-256 为 `95b640a2ba662764cddd1d9bf2b589cae3d4d9b157234748426dd6d2859ed7b1`。两份公开 360 位整数均与本稿直接比较，根的增量依表内顺序分别约为 $1.52343\times10^{-7}$ 和 $1.39140\times10^{-7}$。11 月 26 日公开的第二份构造已复跑其有限检查器和几何检查程序。两个构造在同一侧码位置使用相同 322 点集合 $Z$ 的情形共 1,791 处，分别占本稿的 2,222 处与该公开构造的 1,870 处。本稿不主张这些替换首次出现。公开来源核查日为 2026 年 11 月 28 日。[Inan 原始整数](https://raw.githubusercontent.com/emirhaninan/shannon-capacity-c7/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb/c7/certificate.txt) · [Zenodo](https://doi.org/10.5281/zenodo.24517880) · [PR 398](https://github.com/teorth/optimizationproblems/pull/398) · [协调编辑见证及程序](https://github.com/k4its1t/c7-shannon-capacity-certificates/tree/3f675ffc63f3d9f6189dbca61c8e7cc9d8c0002a/coordinated-edits)

以下两项可选检查通过 HTTPS 从固定版本读取原始文件，核对转录、摘要和侧码位置。第二项也接受本地原始 `witness.json` 作为参数。

```sh
python3 -I -B scripts/verify_sources.py
python3 -I -B scripts/check_edits_source.py
```

## 文件与排版

[外层证书](data/rectangles.json.gz) 的索引从 0 起计。264 条指令构成有向无环图，49 个实现各指向一个节点或经 S3b 组合的三个有序节点。87 个块类型由实现与标签确定。72 个尾三元组各含三个块类型，11 个模板由这些三元组组成。每条父记录含七个前缀块类型及一个尾模板编号。2,401 条父记录直接给出全部矩形。

安装 XeLaTeX、Latin Modern 与 Noto Serif CJK SC 字体，使用以下命令重排两份论文。所需 TeX 宏包列在 [English README](README.md)。`--output DIRECTORY` 可选定 PDF 输出目录。[中文 TeX](paper/c7-capacity-zh.tex) · [英文 TeX](paper/c7-capacity-en.tex)

```sh
python3 -I -B scripts/build_papers.py
```

论文和自有说明采用 CC BY 4.0，自有 Python 代码采用 MIT。BPZ 数据保留 Apache-2.0，Inan 的交换与侧码保留 CC BY 4.0。完整许可与文件对应关系见 [LICENSE.md](LICENSE.md) 与 [FOUNDATION.md](FOUNDATION.md)。
