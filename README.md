# Skolem Problem — Complexity and Effective Algorithms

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
