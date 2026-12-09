# 文献与优先权（检索截至 2026-12-08）

## 直接证据

1. P. Bacik, J. Ouaknine, J. Worrell, *On the Complexity of the Skolem Problem at Low Orders*, arXiv:2507.11234v3。第 1–3 页限定二进制输入与非零末系数，定理 3.1 对每一固定阶给出 Bounded Skolem 到 EqSLP 的析取归约；典型步骤有 p-adic 插值、缩小剩余类、矩阵幂电路及乘积电路。定理 3.6 处理有界零集表示，推论 3.7 给出四阶无界结果。**第 14 页结论已明确指出，指数大小的零点界将给出无界到有界的多项式时间归约。** 作者以非退化序列的最大零点来讨论这一途径；存在性问题只需要一个短见证。归约思路有明确在先文献。https://arxiv.org/abs/2507.11234
2. A. Schönhage, *On the power of random access machines* (1979), pp. 520–529，是上述文献参考 [20] 给出的 EqSLP ∈ coRP 来源。本次通过 BOW 核对了引用及其使用，未独立复核 1979 年原证明。这里是无变量整数电路的零测试。任意多项式电路的确定性 PIT 进展不能直接当作本问题的确定性算法。
3. V. Shirandami, *Pseudo-Effectivity in the Skolem–Mahler–Lech Theorem*，2026 年预印本。首页区分有效界与允许受控例外集的伪有效界。高阶有特征根高度条件，不能用它替换全称的输入假设。https://arxiv.org/abs/2609.32901
4. P. Bacik, *Twisted Rational Zeros and Local-Global Principles for Linear Recurrence Sequences*，2026 年预印本。第 1–2 页说明限制模数为素数幂的局部整体强化有反例；其整数指标可为负，与基线的有限非负指标问题不同。须区分“每个模数都存在某个指标”和“同一个指标在多个模数下幸存”。https://arxiv.org/abs/2609.16392
5. Waterloo 文本第 40、41 节和附录给出声明含义、日期及指纹，已指出固定阶时 B 对 M 为多项式。该页未检得 coRP。数论假设直接取自作者归档，不以二手说明充当证明。https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#st-SkolemProblem

## 检索范围及遗漏

alphaXiv 初检覆盖 Skolem Problem、Bounded Skolem、arithmetic circuit identity testing、linear recurrence sequences、Alpöge；再检 Alpöge + Skolem + coRP 与 EqSLP + arithmetic circuit identity testing + Skolem。候选另含 2409.01221（四阶）、2504.14413（p-adic）、2607.15510（猜想性判定）、2204.13417 和 2308.01152（条件性途径）。这些条目供后续精读。给定的 2612.abc-vojta-announced-results 页面读取失败，不能据此引用作者或定理。Google 查询连接重置。HN 联合查询返回两项评论，MathOverflow 的 Alpöge 查询与有限的回复抽查没有给出明确的当日优先权材料。这些检索可能遗漏未索引网页、讨论和私人交流。

截至本次检索，已定位到 BOW 对归约路线的明确表述和 Waterloo 对多项式高度的明确表述。没有核实谁首先将两者套用于这批声明。条件性 coRP 属于直接应用；本文的可复查工作是核对原始量词、位长、转置系数约定与奇异递推的接口。

## 模零点与等差数列表示（2026-12-08）

alphaXiv 检索使用 binary recurrence、rank of apparition、zeros modulo、arithmetic progressions、idempotents；另查 Gaussian binomial、cyclotomic、q-Lucas。OpenAlex 检索到二阶递推的既有工作，关于三阶精确覆盖的长查询连接重置。查读的资料中：

* W. Hürlimann (2016)，第 1–2 页回顾广义 Fibonacci 递推的 period、rank、multiplier 和 restricted period，并研究向广义 Lucas 初值推广的条件。二阶单类结论在此作自足的轨道论证，不主张二阶结果的优先权。https://doi.org/10.9790/5728-1205023540
* S. Yang, Y. Zhong (2026)，第 2 节式 (2.4)–(2.5) 使用分子分母指标的倍数计数给出 cyclotomic 因子的指数；T. Amdeberhan, R. Tauraso (2024) 第 1 页使用标准 Gaussian polynomial。三阶序列就是高斯二项式，局部整除结构有经典来源。对这里的整数特化能直接通过素因子的乘法阶证明，不需要假设梅森数是素数。https://arxiv.org/abs/2611.38489 · https://arxiv.org/abs/2406.12332

本轮未核实在先文献是否已明确给出“固定正的简单三阶递推，模数为二进制输入，精确普通并集的最优输出大小超多项式”的组合命题。还需考察一元自动机及 semilinear set 输出大小的研究。不能从这次检索推出可发表的新颖性。

## 有限环像链与奇异二阶（2026-12-08）

1. Guangwu Xu 与 Yi Ming Zou，Linear dynamical systems over finite rings，Journal of Algebra 321 (2009), 2149–2155。原文定理 2.1 在有限交换环 R、维数 n 上给出像链在 ⌈n log₂|R|⌉ 后稳定；例 1.1 给出模 8 的二维六步幂零实例。对数级状态瞬态有明确在先工作。本项目需额外证明坐标零点在尾部是单类。https://arxiv.org/abs/0810.3164
2. Kantic 等，On the Dynamics of Linear Finite Dynamical Systems Over Galois Rings，2026 年预印本。第 1 页及算法讨论处理循环模上的有限动力系统，目标为周期长度和树高。其文献 [22] 指向 Xu–Zou，已追溯至原文。https://arxiv.org/abs/2604.01548
3. Panraksa 与 Somasunderam 的有限域二阶轨道研究以 GL₂ 为出发点；Shi 等 2026 年预印本明确研究可逆二阶递推及素数与素数平方的周期。这些结论与奇异部分的单坐标零测试有不同假设。https://arxiv.org/abs/2408.09561 · https://arxiv.org/abs/2603.25343

检索词包括 second-order linear recurrences、preperiod、singular、rank of apparition、finite rings、linear dynamical systems，以及 discrete logarithm、orbit problem 和 finite fields。文献中的固定点系统判定、循环长度和某一坐标的零点下标是三个不同问题。离散对数归约直接用两项指数和表示目标，方法本身初等，整体陈述未取得首创性结论。
补充查询：OpenAlex 对短语 “modular Skolem”、联合短语 “bounded Skolem” 与 “discrete logarithm”、以及 “discrete logarithm” 与 “modular orbit problem” 的三次查询均返回零条。短语匹配会遗漏其他术语下的工作。

## 相位证书的文献边界（2026-12-08）

alphaXiv 针对 Skolem、modular、orbit problem、discrete logarithm、unambiguous 与 linear recurrences 检索。Dong–Shafrir 的首页给出任意有限表示的有限生成正特征交换环上 Skolem 问题的可判定性，明确使用了不同的输入模型。Bacik 等关于 p-adic Skolem 的论文讨论 p 进解析零点，所求对象不同。另一个检索结果 arXiv:2403.00098 已撤回，未用作证据。本轮未定位明确写出“输入二进制复合模数，二阶有界模零点判定属于 UP∩coUP”的既有陈述。有限域循环群、Hensel 型的一阶提升及已分解阶的验证均为标准素材，不能以检索无命中主张原创。https://arxiv.org/abs/2510.27603 · https://arxiv.org/abs/2504.14413

理论核验器使用 Agrawal、Kayal、Saxena 的确定性多项式素性判定定理。程序走另一条路线：给出并核验 p−1 的完整分解与生成元；其可能非唯一是实现与无歧义语言证明的实质区别。https://annals.math.princeton.edu/2004/160-2/p12

## 判别式素因子、Lucas 出现秩与群表示（2026-12-08）

alphaXiv 检索 linear recurrences、rank of apparition、discriminant、Lucas sequences、prime powers、discrete logarithm、composite modulus 后核对如下原文。

* Kimura 的《On Lucas zeta functions and Laxton groups》首页明确给出了初值对在二次代数中的表示以及模标量单位的 Laxton 群，并引用 Laxton 1969 年《On groups of linear recurrences. I》。这确认上轮用到的二次代数语言有直接在先来源。Kimura 使用的系数坐标与本文相差基变换。https://arxiv.org/abs/2611.40834
* Ross、Shen 与 Cai《Cyclotomic Congruences and Lucas Sequences》从经典 Lucas 估值出发研究同余；Cera da Conceição《Explicit Prime Densities for Lucas Sequence Rank Divisibility》首页的出现秩采用初值 (0,1)。须区分“基准序列首次命中的正下标”与“任意初值所对应的余数”。https://arxiv.org/abs/2512.03468 · https://arxiv.org/abs/2604.20014
* Saunders 与 Stephens 的《Residues of Terms of Lucas Sequences Modulo 3^k》研究特定参数及初值下的剩余值频率。本次没有在所读条目中核实任意初值、未分解合数输入和端到端确定性位时间三者并存的既有算法。OpenAlex 返回《The p-Adic Valuation of Lucas Sequences》的 DOI，当前读取接口未取得全文，故未将其某个定理当作证明依据。https://arxiv.org/abs/2511.00722 · https://doi.org/10.1080/00150517.2016.12427821

## 光滑阶方法的在先工作

* Pohlig 和 Hellman 的原文摘要明确给出 p−1 仅含小素因子时有限域离散对数的改进算法。SMOOTH_ORDERS.md 的逐位搜索使用这条经典路线，并在证明中单独处理复合模数商群可能非循环时的成员资格。https://doi.org/10.1109/TIT.1978.1055817
* Williams 的原文摘要以 p+1 只有小素因子为条件，用于发现合数的因子，并说明与 Pollard 的 p−1 方法类比。这是用光滑指数和 Lucas 算术识别素因子的直接在先工作。本项目的输入允许模所有素因子的局部阶均光滑，此时提取结果可为整个合数，随后仍需恢复任意初值的共同相位。https://doi.org/10.1090/S0025-5718-1982-0658227-7
* Helmreich 和 Webster 的全文给出固定判别式下的 Lucas 伪素数、p−(Δ/p) 类型的局部条件及其枚举；主要任务是列出伪素数。文献核查还未确定任意初值、完全不提供分解、同时输出可解部分和剩余模数的组合命题是否已有相同表述。https://arxiv.org/abs/2306.17691

## 出现秩极值的历史来源

* Sallé, A Maximum Value for the Rank of Apparition of Integers in Recursive Sequences, Fibonacci Quarterly 13 (1975), 159–161。已核读原刊第 159 页，其定理假设递推 Rₙ₊₁=aRₙ+bRₙ₋₁ 中 b=±1、a,Δ>0、R₀=0、R₁>0，结论为出现秩至多 2M。该页已经使用 odd p±1,p 三种界和偶因子合并时的节省。https://www.fq.math.ca/Scanned/13-2/salle.pdf
* E. Trojovská (2020) 引言和历史引文记录 Sallé 的 Fibonacci 界及 Marques 的进一步界；固定 Fibonacci 达到该上界的例子 6·5ᵏ 不是原创。https://doi.org/10.3390/math8010124
* Renault 的期刊摘要界定了对一般整数系数且 determinant 与模数互素时的 period、rank 和 order，其 order 是 period/rank，与本文 projective order（等于 rank）不同。2024 年后续综述主要处理 Lucas 序列周期、进入点与阶的关系。https://doi.org/10.4169/math.mag.86.5.372 · https://arxiv.org/abs/2408.14632

原刊第 160 页明确列出 Fibonacci 恰在 6,30,150,750,… 达到 2M，并给出 Pell 情形 4M/3 的等号例；第 161 页用 a=4,b=6 及 3|M 说明一般系数可能没有正下标模零点。该反例有 gcd(b,M)>1，恰落在本文可逆假设之外。补查有限环射影线性群元阶的索引时，所返条目主要涉及有限域或其他环上图结构，尚未定位到完整极值公式的先前出处。https://www.fq.math.ca/Scanned/13-2/salle.pdf

## 高阶素数幂与有效插值

* Bacik–Ouaknine–Worrell 定理 2.5 在 p>d+1 且 p 不整除常数项时，已明确给出 Strassmann 指数 ≤d−1，并用 Cayley–Hamilton、Mahler 系数和阶乘估值证明；作者追溯到参考 [24, Lemma 2]。本项目的大素数界及核心插值步骤对应该方法。其引理 3.3 还给出缩放后估值至多线性增加；本文后续检验小素数与非可逆输入的统一参数复杂度。https://arxiv.org/abs/2507.11234
* Bodin–Drouin, Solutions of a polynomial equation modulo a prime power, Lemma 4.4、§7.1、Prop. 7.2 已给出归一化剩余次数、根树宽度与有限模数解集的球覆盖，并列出更早来源。本项目的多项式模根压缩直接采用这个机制。https://arxiv.org/abs/2510.07168
* Mukhamedov 研究局部插值的有限精度 Strassmann 证书以及余类细化；Bacik–Ouaknine–Purser–Worrell 区分精确 p 进零点、重根和整数命中。前者的解析指标、后者在 p 进 Schanuel 猜想下的终止性均应与给定精度的整除零点区分。https://arxiv.org/abs/2607.14339 · https://arxiv.org/abs/2504.14413
* Tonelli-Cueto 研究平方自由 p 进多项式的根隔离；Shin 研究三维范数环中局部迹函数的奇异支及特殊三次提升机制。它们都构成本轮的相关在先研究。https://arxiv.org/abs/2203.07016 · https://arxiv.org/abs/2605.21939

## 参数化 Bounded Skolem 与主动采用坏素数

BOW 第 3.2 引理选 p>d+1 且 p∤a₀，p 的上界取决于 (d+1)!|a₀| 的对数，后续步长至多 p^{d²}；原文表述为每个固定 d 的多项式时间。其第 3.3 引理用全局有效次数约束细化后的系数估值。研究稿复用这一隔离思想，改用投影和整数 Hankel 行列式处理固定的坏素数 2；最高最小估值系数的有限环证明也覆盖小素数。作者建立的大素数界追溯到 van der Poorten–Schlickewei (1991)，该文摘要用阶数、定义域次数和根的素理想因子个数界定零点数。https://arxiv.org/abs/2507.11234 · https://doi.org/10.1017/S0004972700029646

以 parameterized complexity、fixed-parameter tractable、Bounded Skolem 等词检索，最直接匹配仍为 BOW、On the p-adic Skolem Problem 及计数版、特定下标集合的工作。本次检索未核实一个现成的、指数中不含 d 的统一位时间归约；检索缺失不能证明优先权。后续应对经典 p 进指数多项式、矩阵幂零测试及坏素数局部估值的非 arXiv 文献扩展核查。https://arxiv.org/abs/2504.14413 · https://arxiv.org/abs/2403.00098 · https://arxiv.org/abs/2308.01152

## 二进制估值树与单叶证书（12 月 9 日）

Antony 与 Barman 的三阶递推论文研究 Tribonacci 估值猜想推广及阶乘丢番图应用。Boultinghouse 等讨论奇素数下二次多项式的估值树；Snyder 分析多项式乘积的估值树和终端节点。此处对既有估值树概念不作首创主张。当前测试的是任意阶有限精度递推、从 k+1 个样本验证整片进程，以及这些证书在统一有界隔离证明中的精度接口。https://arxiv.org/abs/2402.18279 · https://arxiv.org/abs/2309.16637 · https://arxiv.org/abs/2308.11718

## 统一消退化步长与单条递归路径

Kelmendi（LMCS 2023）§3.1、定理 3.2 引 Everest、van der Poorten、Shparlinski 与 Ward 的《Recurrence Sequences》(2003)，给出一个公共周期至多 2^{O(d√log d)}，其全部剩余类子序列均非退化或恒零。定理在此处依 Kelmendi 正文核读，专著原定理尚未直接复核。同节明确使用不同特征根的商及其单位根阶的最小公倍数。本文的单指数估计只覆盖使局部算法递归的碰撞，允许终端剩余类仍退化。两者所界定的步长具有不同的用途。https://doi.org/10.46298/lmcs-19(4:16)2023

《Twisted Rational Zeros and Local-Global Principles for Linear Recurrence Sequences》也从标准的非退化子列分解出发讨论局部与整体零点。以上核查没有确定本文的参数化决策界在文献中的优先权。https://arxiv.org/abs/2609.16392

## Newton 边的剩余多项式

Moraes de Oliveira–Nart 从归纳赋值定义并计算剩余多项式算子，追溯了 Ore 和 Montes 的工作；Guàrdia–Montes–Nart 在局部理想计算的原文中同样使用斜率片段及其剩余算子。2026 年《Computating decomposition groups and inertia groups using Newton polygons》给出沿格点取系数的 associated polynomial 定义。因此 SLOPE_LATTICE.md 中 H 的来源是已有 Newton 多边形理论。本项目具体验证其与整数递推逐相位转移、降阶及二进隔离的关系。https://doi.org/10.1016/j.jpaa.2021.106668 · https://arxiv.org/abs/1005.1156 · https://arxiv.org/abs/2606.26888

## 有限线性群中的大阶元素

Guest、Morris、Praeger、Spiga 的《Affine transformations of finite vector spaces with large orders or few cycles》定理 1.1 和第 3 节在 p^d/4 阈值研究仿射变换，其二元域讨论明确使用 Singer 循环及互素次数。本文严格半数区间的大阶线性元结构属于该在先工作的范围。需单独评估的论证是这些次数在 Skolem 降阶路径各层间的互斥，以及单位根消去所加的对数限制。https://doi.org/10.1016/j.jpaa.2014.04.023
