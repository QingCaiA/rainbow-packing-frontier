# 文献查新与结论边界

检索截至北京时间 2026 年 12 月 13 日。以下比较按照[论文](PAPER.md)的量词。每片单独彩虹，跨片允许重色，要求点不交。宿主边染色任意，颜色数指实际出现的颜色。未将任何检索缺口当作首创证明。

## 原题、时间及最接近的上界

* Luyi Li、Xueliang Li 的 [2022 年论文](https://doi.org/10.1016/j.dam.2022.05.016)在[末节猜想 4.1](https://cfc.nankai.edu.cn/_upload/article/files/64/96/0f291f2a4669a8f0d8ed8fe74459/de24acd6-f53e-4a8f-aeac-3089bf022880.pdf#page=16)讨论 $n\ge5m$、$e+c\ge\binom{n+1}2+6m-6$ 时的点不交版本。该猜想已被后来的构造推翻。不能把原论文关于边不交的若干定理当作点不交保证。
* [CMU SUAMI 2023 项目记录](https://www.cmu.edu/math/undergrad/suami/2023/index.html)和 [Young Mathematicians Conference 2023 摘要第 27 页](https://ymc.osu.edu/sites/default/files/2023-08/ymc_2023-2.pdf#page=27)已有这个方向的报告。Kritschgau、queer、Young、Zhou 稿件署期 2023-07-10，[arXiv 2402.18053 v1](https://arxiv.org/abs/2402.18053) 的可核公开日期为 2024-02-28。未用会议摘要推断猜想全部量词的最早公布时间。
* [原文第 1 至 4 页](https://arxiv.org/pdf/2402.18053#page=2)将 proper $mK_3$ 定义为点不交的彩虹三角形族。猜想 1.4 对所有 $m\ge1$ 和所有 $n\ge5m+2$ 的边染色简单图，门槛是严格大于 $\binom n2+mn-\binom{m+1}2$。命题 1.5 是较松的一般宿主充分条件。定理 1.6 对完全图在 $n\ge9m+8$ 达到上述精确色数上界。构造 2.1 给 $B_m$，第 4 页的大团构造给 $C_m$。这两项下界、它们的交点及单独的旧定理范围都不算本工作新发现。
* 在查到的同口径材料中，最近的直接基线是 [QingCaiA 公开前作，提交 6713199](https://github.com/QingCaiA/rainbow-triangle-packing/tree/671319952b2ae3e0254a576cf7e8335fab57ec72)，日期 2026-12-13。它对任意宿主证明 $n\ge7m+6$，并在 $n\ge7m+7$ 且 $n>7m+4r$ 得到差额为 $r$ 的覆盖与缺边结论。其单片估计、交换及交叉计数作为明确署名的证明依赖。仅将同题范围的差集、全阶分类以及新增结构推论列为增量。前作关于任意删边预算的定理没有在此重新发布。
* [作者目录](https://www.jkritschgau.com/publications)作为题名、版本比对线索。没有把目录状态视为期刊发表或未被解决的证明。

## 等价术语与较强目标

| 来源 | 与本文的关系 |
|---|---|
| [Fang、Győri、Xiao，2021-06-15](https://doi.org/10.1007/s00373-021-02351-4) | 他们定义的 $\mathrm{pr}(K_n,G)$ 正是禁止正常边染的目标副本时的最大用色数。在 $G=mK_3$ 时，副本中相邻边异色恰等价于逐片彩虹。其一般结论以去掉匹配得到的图族和 $o(n^2)$ 表述，不能给出这里两个随参数交叉的精确函数。本文的完全图命题也按这个等价问题检索。 |
| [Wu、Zhang、Li、Xiao，2022-01-10，定理 1 至 4](https://arxiv.org/pdf/2201.03424#page=3) | 他们的 $\mathrm{ar}(n,mC_3)$ 要求整个并图全局异色。[第 6 页第一构造](https://arxiv.org/pdf/2201.03424#page=6)的逐点单色扩张已经排除逐片打包，本文据此实现大团例。定理 2 在 $n=3m$ 的更强目标上界直接给出本文该点，故不主张该点新颖。大阶定理 4 的二次量级不能给固定 $m$ 的线性精确值。第 4 页单色跨边连接的另一实现见 Kritschgau 等，两种实现只比较用色数和禁止性质。 |
| [Liu、Ning、Tian，2025-10-02，定理 1 和 4](https://arxiv.org/pdf/2510.01880#page=3) | 定理 1 否定 Wu 等对全局异色版本提出的猜想。定理 4 对逐片彩虹要求 $\delta^c\ge(n+m)/2$ 且 $n\ge42.5m+48$。这是最小色度条件，实际用色总数允许集中在部分顶点。 |
| [Chen、Li，2026-12-01，定理 1.1](https://arxiv.org/pdf/2612.12595#page=2) | 对固定的指定奇圈长度表和充分大阶数，最小色度门槛分别处理逐圈和彩虹并图两种目标。不能直接代入本工作的边数加总色数条件。 |
| [Moon，1968](https://doi.org/10.4153/CJM-1968-012-x)，[Allen、Böttcher、Hladký、Piguet，2014-03-15 预印本](https://arxiv.org/pdf/1403.3837#page=2) | 普通图的点不交三角形极值已有局部替换和多种竞争构造。后文定理 2 引述 Moon 的大阶界，定理 6 处理充分大 $n$ 的各打包规模，定义 8 讨论局部增广。每色只取一条边得到普通图，只能由此控制代表边数，固定目标时该上界仍可含二次项。本文利用了代表边以外的底边及其颜色缺席条件。没有把换片思想本身算作首创。 |
| [Li、Ning、Xu、Zhang，2012-12-27 预印本，定理 1](https://arxiv.org/pdf/1212.6348#page=2)，[Fujita、Ning、Xu、Zhang，2017-05-10 预印本，定理 2](https://arxiv.org/pdf/1705.03675#page=3) | 无彩虹三角形时 $e+c$ 的上界和等号递归刻画已有先例。本文的 $m=1$ 情形与饱和色删点沿用这些背景，未重做单片内部分类型。净损失总和以及如何将其放入多片二维计数，应与单片极值公式分开评估。 |

## 逐项增量及方法的断点

1. **完全图。** 证明了所有阶数最大值的上界及交点以上的覆盖结构。交点以下，两条线中更高的是大团例。在 $n<3m$ 时点数不足，在 $n=3m$ 时有上述全局彩虹先例。在原定理和前作已经覆盖的大阶区域，存在性蕴含不重复计算。[定理 1](PAPER.md#1-the-two-competing-constructions)没有要求找到每一种取等染色，特别没有给交点和大团一侧的全分类。
2. **一般图。** 无条件起点由 $7m+6$ 降至 $6m-1$。同时在 $n\ge5m+d-1$ 允许任意独立数至多 $d$ 的宿主，$d$ 可随参数增大。还没有消掉 $5m+2\le n\le6m-2$ 中对大独立集的限制。未提出一般图的两线精确公式。
3. **净损失和两种计数。** 旧的三行证明逐行使用交叉计数。当删点净损失下界约为 $k$ 时，每行仍可能花费约 $3k$，三行直接得到约 $9k$，而交点处只能支付 $7k+2$。新证明对最小损失点先取一条会消失的边，再找与它同片的另外两点。这个顺序既保留联合消失色，又只需两行大额估计。仅有取最小值的策略也不够。四行引理利用两种替换方式的共存，列引理结合余图全部损失之和；二者分别给出一般界和临界界。六点基例及一片四行交集分析避免了从渐近结论跳到小阶。
4. **稳定性。** 新结果包括完全图在 $n\ge5m-1$ 的等号核心，以及一般宿主在论文式 (2) 下的核心与缺边界。单片的 $r(r+1)$、删掉必要顶点后的差额递推及核心提取来自上述前作。新范围和旧范围随 $r$ 变化，未宣称新假设对全部 $r$ 都更宽。查新未发现覆盖上述全部参数的现成证明。

## 公开形式化与跨题来源

搜索公开代码时检出 Google DeepMind 的 [formal-papers-2024 中的同篇论文](https://github.com/google-deepmind/formal-papers-2024/tree/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2402.18053)，核对的仓库提交日期为 2026-12-10。[README](https://github.com/google-deepmind/formal-papers-2024/blob/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2402.18053/README.md)说明原猜想作为 Prop 表达。[CompleteGraphs.lean](https://github.com/google-deepmind/formal-papers-2024/blob/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2402.18053/Papers/arxiv_2402_18053/CompleteGraphs.lean)的终端结论使用 $9m+8$。[Constructions.lean](https://github.com/google-deepmind/formal-papers-2024/blob/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2402.18053/Papers/arxiv_2402_18053/Constructions.lean)已有两种障碍及 $5m-2$ 比较。该项目只作来源核对，未在此重编或引入源码。不能主张首次将该问题、旧上界或竞争构造写入 Lean。

[配额原题](https://arxiv.org/abs/2309.05606)与这里的实际用色数有不同量词。[含环伪森林](https://github.com/QingCaiA/rainbow-cycle-budgets)、[蝴蝶图](https://github.com/QingCaiA/rainbow-windmill-budgets)和[一般风车](https://github.com/QingCaiA/rainbow-friendship-order)提示从叶端重新统计中心目标。[书图](https://github.com/QingCaiA/rainbow-book-quotas)、[书脊端点粘合](https://github.com/QingCaiA/rainbow-book-gluing)和[完全二部图](https://github.com/QingCaiA/rainbow-biclique-quotas)显示端点相邻及共用目标会改变容量。这里真正可复核的迁移是为一份已给的任意染色建立有两种替换规则的关联表，并在旧片上逐列约束，得到新极值上界。

[退化度二分离](https://github.com/QingCaiA/rainbow-degeneracy-two)、[九点障碍](https://github.com/QingCaiA/split-obstructions)、[小 2-树](https://github.com/QingCaiA/rainbow-triangle-trees)、[划分反例](https://github.com/QingCaiA/rainbow-quota-separations)、[全邻点反例](https://github.com/QingCaiA/rainbow-cone-obstruction)和[一般 2-树](https://github.com/QingCaiA/rainbow-two-tree-orders)提醒结构条件有适用范围。[仙人掌](https://github.com/QingCaiA/rainbow-cactus-order)、[三角形链](https://github.com/QingCaiA/rainbow-cactus-chains)、[共端路径](https://github.com/QingCaiA/rainbow-theta-order)显示不能假定增长阶只有三种。[多尺度列配额](https://github.com/QingCaiA/rainbow-quota-packing)、[路径传递](https://github.com/QingCaiA/rainbow-path-transfer)和[正常边染色的规避色谱](https://github.com/QingCaiA/square-palette-threshold/tree/528bb918a1a362f15bdf359455253a77ea50c405)分别针对模板、粘合、正常染色等要求，均未作为本文打包结论的前提。没有用未公开材料作为可引用的定理。

## 检索范围

按作者、题名、猜想编号和编号 2402.18053 查原始论文、作者目录、相关会议及项目摘要，并交叉检索 vertex-disjoint rainbow triangles、proper mK3、properly coloured copies、locally rainbow、pr(Kn,G)、anti-Ramsey number、packing、saturated colors、missing edges、stability、independence number 及中文等价词。完成形式化后复查两条极值公式、交点、最小色度、饱和度和局部正常版本，并使用论文全文检索与 GitHub 官方公开代码搜索。GitHub 词组包括 2402.18053 rainbow、Kritschgau rainbow triangles、proper mK3 及 rainbow triangles 加 Lean 语言限定。

DataCite 返回该 arXiv DOI 的引用计数为零。Semantic Scholar 返回 429，OpenAlex 的这次查询没有得到可用的完整被引列表。索引还漏掉了部分已知仓库，因此对重要前作另查固定版本。不排除付费全文、其他语言、未编入索引、刚上线或独立进行中的工作。以上证据不足以确认全球优先权、方法首创、首次形式化、同行评审或期刊水平。
