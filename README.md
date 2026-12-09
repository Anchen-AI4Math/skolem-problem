# Skolem Problem — Complexity and Effective Algorithms

## Lean 构建与证明范围

在 `formal/` 目录运行 `lake build`。从 `RecurrenceInput.lean` 的 `sampled_recurrence_decision` 可检查有限模筛与随机判定的单侧错误；从 `DyadicRootCover.lean` 的 `interpolated_cover` 可检查插值分支的候选数和完备性。完整单指数位时间界的剩余依赖见 `THEOREM_DAG.md`。

## 当前主结果（研究稿）

DYADIC_BOUNDED_SKOLEM.md 给出 Bounded Skolem 的统一参数化候选隔离和单侧随机算法，在阶数 d、含二进制区间上界的输入位长 L 下，纸面时间界为 2^{O(d)}(1+L)^{O(1)}，跨层步长与位长证明见 SINGLE_EXPONENTIAL.md。有界结论不依赖宣布的数论结果；扩展到无界问题需要 skolemBound_explicit。整体证明待独立审阅，优先权待核实。运行 `python -B experiments/dyadic-isolation/baseline.py`、`python -B experiments/dyadic-isolation/test_boundaries.py` 以及 `lean DyadicPrecision.lean`。求解函数 `decide(coefficients, initial, bound)` 接收从旧到新排列的系数，区间为 [0,bound]。实验之外默认使用系统随机源。


从 STATEMENT_AUDIT.md 阅读两份归档声明，从 THEOREM_DAG.md 阅读条件性 coRP 推论与独立模筛命题。LITERATURE.md 给出证据级别和优先权检索范围，RESEARCH_PLAN.md 记录研究路线，RESEARCH_LOG.md 记录实际运行。paper.tex 和 paper.pdf 为英文工作稿。

## 复现

* 使用 CPython 3.14.7 运行 `python baseline.py`。仅使用标准库。复现实验管理记录可选择基线 Exact and modular bounded scans 的同一提交重新运行。固定种子 20261208，逐项扫描闭区间 [0,4095]，按时间正序保存系数。固定列表与逐实例测量亦见 baseline-log.txt。比较实例、候选数与零点数；时钟与分配器读数随机器变化。
* 在安装 elan 的环境中运行 `lean Sieve.lean` 和 `lean FixedModuli.lean`。lean-toolchain 固定版本，只使用 Std。两份作者源码单独存档，编译本项目引理无需引入其顶层定理。
* 运行 `tectonic paper.tex` 构建工作稿。首次构建可能获取 TeX 字体。归档地址与摘要见审计文档，可用 `tar -tf sources/statements_only.tar.gz` 查看全部文件。
* 基线逐步生成精确整数和模 1155 的状态，用真零点指标集合检查候选覆盖。对各扫描单独计时三次取中位数，再单独测一次 tracemalloc 峰值（含输出索引列表）。这两列衡量筛选与精确扫描本身，筛选耗时不含候选的精确复核。

项目自有 Lean 文件验证递推模筛和逻辑蕴含。条件性复杂度证明使用明确列出的外部文献和未证声明；研究计划中的其余问题保持开放。

## 固定三阶递推的精确候选表示

MODULAR_ZERO_COVERS.md 给出无条件的二阶与三阶对照、固定高斯二项式序列的闭式、两个精确覆盖数和二进制输入长度。CRTProgressions.lean 核验局部三项引理与递推恒等式。用 `python crt_filter.py 217 13` 可从数值模数恢复周期 15 并判定下标 13 幸存。复现实验运行 `python experiments/crt/baseline.py`，代码只依赖 Python 标准库，原始逐行结果在同目录 run.log。论文新增章节的排版源为 modular-covers.tex。
专用识别器的回归检查运行 `python -B -m unittest test_crt_filter`。

## 任意二阶模递推

BINARY_MODULAR_TAILS.md 给出短前缀和单剩余类定理、达到上界的例子，以及从离散对数搜索到尾部相位和有界模判定的归约。实现、实验脚本和原始日志在 experiments/binary-tails/。示例 `python experiments/binary-tails/binary_zeros.py 2 0 0 1 16` 对应系数 A,B，初值 x,y 和模数 m，输出截止点 8、掩码 85 及此后全零的模尾部。掩码第 i 位为 1 表示第 i 项模 m 为零。运行 `python -B experiments/binary-tails/test_queries.py` 检查计数与二分查询；运行同目录的 baseline.py 可重放穷举实验。Lean 引理用 `lean BinaryTails.lean` 校验。位复杂度为多项式的阶段截止到 prepare，finish 可能枚举长轨道。

## 模零点证书

PHASE_CERTIFICATES.md 证明二阶有界模零点判定属于 UP∩coUP。PhaseLift.lean 形式化其中的一阶提升恒等式。experiments/phase-cert/ 包含验证器、仅面向小素因子的证书生成器、鉴伪测试及完整实验。可在 PowerShell 或其他支持管道的 shell 中运行：

    python -B experiments/phase-cert/certificate_cli.py prove -1 2 -2 -1 25 1 | python -B experiments/phase-cert/certificate_cli.py verify -1 2 -2 -1 25 1

应得到 exists=false、period=25、residue=2。输入依次为 A,B,x,y,m,N，区间是闭区间 [0,N]。独立检查可用 python -B experiments/phase-cert/test_certificates.py 与 lean PhaseLift.lean。可运行验证器校验 Lucas–Pratt 素性见证；理论上的唯一证书使用确定性多项式素性测试。

## 判别式支撑模数上的确定性算法

RAMIFIED_PHASES.md 证明可以直接用二进制合数模数求相位，无需提供分解或素数相位见证。实现及逐项实验在 experiments/ramified/。运行 `python -B experiments/ramified/ramified.py -1 8 0 1 225` 可得到 0 mod 75；初值改为 15,121 后尾部为空。若输出 answer=None，请把 relative_class 同 residual 上的归一化尾部条件相交。运行 `python -B experiments/ramified/test_ramified.py`、`lean RamifiedBase.lean` 可复核边界情况和整数无零点族；运行同目录 baseline.py 可复现实验。

## 光滑局部阶

SMOOTH_ORDERS.md 给出可检验的二阶子类。运行 `python -B experiments/smooth/baseline.py` 复现实验，`lean SmoothConflict.lean` 检查整数无零点族。调用 `solve(a,b,x,y,m,cutoff)` 可取得完整描述，或已解相位及剩余模数。实验目录中的 run.log 保存了原始观测。

## 模筛排空区间所需的模数

RETURN_TIMES.md 给出固定模数上可逆二阶系数的最长返回时间公式与移位 Fibonacci 的区间证书下界。运行 `python -B experiments/extremal/baseline.py` 与 `lean ReturnBounds.lean` 可复核实验和已形式化引理。

## 任意阶的素数幂模筛

PRIME_POWER_COVERS.md 给出随精度增长仍有有界个尾部同余类的算法，包括非可逆输入。`python -B experiments/prime-cover/baseline.py` 复现实验，`lean CubicObstruction.lean` 核查一族不可约三阶整数递推的全下标无零点证书。

## Hankel 引理与可核查的取样证书（12 月 9 日）

SAMPLED_PRECISION.md 给出任意维 Hankel 精度界的 Lean 对应关系、叶子判据及只取递推样本的隔离方法。formal/ 是锁定 mathlib 的独立 Lean 包。运行 `python -B experiments/sample-certificates/baseline.py` 复现实验；当前目录下的 `dyadic.decide(a,v,N,kernel="samples")` 使用取样后端。多项式后端保留为默认值与对照。

SLOPE_LATTICE.md 给出分数斜率的整数矩阵及模 2 剩余特征式。experiments/graded-slope/dyadic.py 的有界判定入口使用逐项精确整除的取样；每个相位仍单独检验最小阶。formal/SlopeLattice.lean 验证了到固定临界矩阵幂的特征式等价。

RESIDUE_BRANCHES.md 给出显式树的步长上界 2^d d^{4+o(1)} 和顶点数上界 2^d d^{5+o(1)}。formal/ResidualFace.lean 已机验完整相位的特征式和稳定像秩。树界现为纸面证明。

## 稳定分支的候选数已在 Lean 中验证

在 formal 目录运行 `lake build`。EffectiveDegree.lean 将矩阵插值与根树相接，证明每个满足可见性和精度条件的 k 维稳定分支只需至多 2(k−1) 个候选。ProjectorLift.lean 证明从模 2 尾周期构造的稳定投影在截止点之后恢复原矩阵轨道。定理的具体输入与未完成的复杂度步骤见 THEOREM_DAG.md。

integer_phase_cover 已将同一结论接到整数矩阵的原始相位观测：给出可核查的模 2 周期、非零种子和 Hankel 行列式条件后，整个窗口最多需要 min(N+1,kE)+2(k−1) 个候选，包括截止点之前的前缀。

regular_integer_phase 进一步从输入选择周期和精度，只需核查模 2 矩阵的 k 次幂非零、所研究相位的整数 Hankel 行列式非零。BinaryPeriod.lean 给出可执行的周期搜索与随特征多项式非零根部分次数变化的上界。

IntegralDescent.lean 证明奇异 Hankel 相位在全部下标上满足严格低阶的整数首一递推。integer_phase_alternatives 将此结论和非奇异相位的候选界接到同一输入。
