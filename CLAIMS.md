# 定理、量词与证明索引

[论文](PAPER.md) · [逐项声明和依赖公理](Audit.lean) · [实测记录](verification/check.txt)

Lean 声明都在 `Pack` 命名空间。形式化允许任意线序类型上的有限顶点集。线序只用于给无向边选一个方向，不施加单调着色条件。有限简单图可对顶点编号，颜色名用自然数，非边的标签不进入统计。下界用自然数的前 $n$ 个点。

| 论文或命题 | 主声明 | 核查重点 |
|---|---|---|
| 图、计数、打包 | [Basic](Pack/Basic.lean#L14) · [pack_size](Pack/Stars.lean#L85) · [total_pairs](Pack/Holes.lean#L62) | `Graph` 是无环对称邻接及对称标签。`colors` 取实边标签的像。`Tri` 查三边及三对异色。`Packing.add` 只排除已用顶点，`Has` 量化覆盖点集 |
| 定理 1 精确式 | [optimum](Pack/Exact.lean#L71) · [optimum_upper](Pack/Exact.lean#L96) · [optimum_attained](Pack/Exact.lean#L111) | 任意 $m\ge1,n\ge0$，上界在所有完全图上，存在性在同阶完全图上。零阶单独处理 |
| 两种障碍 | [sharp](Pack/Sharp.lean#L90) · [clique_count](Pack/Clique.lean#L67) · [clique_obstruction](Pack/Clique.lean#L88) | 已知下界。后一声明含实际色数及其与线性门槛之差，用整数避免自然数截断 |
| 完全图线性区间和等号 | [complete_threshold](Pack/Rigidity.lean#L18) · [complete_equality](Pack/Rigidity.lean#L59) | 分别为 $n+2\ge5m$ 和 $n+1\ge5m$。后者明确给出无彩虹核心的大小和用色数 |
| 定理 2 一般宿主 | [envelope](Pack/Main.lean#L56) · [edit_bound](Pack/Packing.lean#L9) · [packing](Pack/Packing.lean#L20) | 先对每个正阶证明修正式，再得原形式的严格边色和不等式。$d\ge1$ 是[所有独立集大小的上界](Pack/Pivot.lean#L123) |
| 无限制与临界特例 | [unrestricted](Pack/Packing.lean#L34) · [critical](Pack/Packing.lean#L41) | 前者只需 $6m\le n+1$，后者要求独立数至多 3 及 $5m+2\le n$。均无最小色度条件 |
| 定理 3 覆盖 | [essential](Pack/Stability.lean#L26) · [core](Pack/Stability.lean#L88) | 形式化的 `deficit` 为论文差额的两倍。核心无一片打包等价于安静集，见 [quiet_of_no_one](Pack/Main.lean#L51) |
| 缺边与零差额 | [near](Pack/Near.lean#L17) · [equality](Pack/Near.lean#L43) | 前者含 $m=1$ 无阶数限制的分支。后者给缺边为零和颜色增量等于核心外边数的精确等式 |

## 核心引理

| 证明位置 | Lean 入口 | 作用 |
|---|---|---|
| §2 | [lost_eq](Pack/Pivot.lean#L148) · [exchange](Pack/Exchange.lean#L93) · [cross](Pack/Cross.lean#L22) · [capacity](Pack/Capacity.lean#L10) | 单点损失恒等式、两个角色的替换、跨叶缺度结算。后三项来自前作 |
| §2 式 (3) 至 (5) | [active](Pack/Pivot.lean#L73) · [pivot](Pack/Pivot.lean#L131) · [charge](Pack/Charge.lean#L8) · [row_limit](Pack/Cost.lean#L13) · [pivot_cost](Pack/Cost.lean#L41) | 只禁止经过指定点且有饱和边的三角形也可用零片交叉计数。选出第一行，排除已消失的内部颜色，再付两行 |
| §3 式 (6) 和 (7) | [total_inside](Pack/Total.lean#L143) · [links](Pack/Links.lean#L11) | 无彩虹余图的总净损失界、从所有饱和色中分离能同时满足两种兼容条件的代表 |
| §3 式 (8) | [two_edges](Pack/Pairs.lean#L92) · [four_rows](Pack/Four.lean#L165) · [two_pair_bound](Pack/Links.lean#L85) | 孤立点分支或两条不交边。四行计数只用规定的行内及行间三角形 |
| §3 式 (9) | [columns_max](Pack/Columns.lean#L131) · [column_bound](Pack/Minimum.lean#L11) | 按列换序。后者只用余点集的独立数上界 |
| §4 | [cap_triple](Pack/Envelope.lean#L38) · [pay_pivot](Pack/Envelope.lean#L58) · [cheap_triangle](Pack/Main.lean#L35) | 处理同阶删点与降目标删三点的不同代价，允许归纳穿过临界阶数 |
| §5 | [triple_minimum](Pack/Dense.lean#L10) · [single_block](Pack/SingleBlock.lean#L29) · [six](Pack/Six.lean#L86) · [dense_minimum](Pack/Dense.lean#L72) | 余点取三行、单片四行、六点基例和 $k=2,n=12$ 的额外估计 |
| §5 | [tent_triple](Pack/Tent.lean#L38) · [complete_bound](Pack/Exact.lean#L10) · [two_lines](Pack/Exact.lean#L76) | 临界点前三段预算、全阶归纳和两条极值函数的恒等式 |
| §6 | [deficit_erase](Pack/Stability.lean#L12) · [tight](Pack/Tight.lean#L17) · [single_holes](Pack/Defect.lean#L47) | 必要顶点删损、单片紧星和二次缺边界，均沿用前作 |

`cap`、`tent`、`deficit` 为避免半整数均采用加倍形式。形式化使用 $k=m-1$。所有源文件以 [Pack.lean](Pack.lean) 为入口。检查覆盖私有引理和编译器生成声明。历史、文献优先权和实验属于独立于数学证明的说明。
