# 两份原始声明的量词审计（2026-12-08）

档案取自 https://alpo.ge/statements_only.tar.gz ，SHA-256 为 8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796。完整压缩包与两份逐字节摘出的源文件在 sources/ 下。Waterloo 网页附录将同一大小与摘要前缀的版本记为 12 月 7 日已提供，不能由本次访问确定首次公告日。两文件各以 theorem statement : Statement := sorry 结束。以下解释源码中的命题，不把这些占位符引入自有证明。

## SkolemProblem

* tower(0,x)=x，tower(h+1,x)=2^tower(h,x)。recStep 对任意 N 个整数状态左移，末尾追加 Σ c[i]s[N−1−i]。recSeq 取第 k 次迭代的首项，N=0 时恒零。recSeqList 以系数列表长度定阶，初值不足用 0 补，过长截断。
* SkolemBound(B) 对每个自然数 N,M 和每对长度 N 的整数向量，逐坐标要求 |c[i]|、|u0[i]|≤M。如果某个自然数指标为零，就有某个 k≤B(N,M) 为零。无最小阶、可分性、非零常数项或非退化条件。skolemBound_explicit 将 B 实例化为 skolemExplicit。computable_skolemExplicit 单独断言它二元可计算。
* SkolemDecidable 是所有列表对上“存在自然数零点”的 ComputablePred。SkolemZeroSet 要求存在一个统一可计算函数 Z 输出两个有限列表，对每个输入和每个 k，零点当且仅当出现在第一表中，或第二表某对 (r,l) 满足 r≤k 且 k%l=r%l。没有要求列表不交、有序、规范化或 l>0。Lean 中 k%0=k，故零步长表示单点。
* torsionBound(d)=(2d)^(d+1)，skolemPeriod(N)=torsionBound(N!)!。ZerosPeriodicFrom(f,L,B) 对所有严格大于 B 的 k,k'，若同余模 L，则是否为零相同。SkolemZerosPeriodic 对所有满足上述高度约束的输入给出 P(N)>0 和该周期性；skolemZerosPeriodic_explicit 取上述周期和显式 B。这里只比较零点指示函数。
* IsLinearRecurrence 在另一种系数顺序下要求每个 m 都有 u[m+k]=Σ a[i]u[m+i]。recurrenceCharPoly 为有理系数首一式 X^k−Σa[i]X^i，此处 a 是前一表示的逆序。IsSimpleRecurrence 还要求多项式可分、常数项非零、所有系数和前 k 项绝对值≤H。
* PositivityThresholdWith(N) 对每个 k,H,a,u，在上述 simple 条件和最终非负假设下给出 m≥N(k,H) 时非负；PositivityFiniteWith(N) 在相同 simple 条件下，从闭区间 0≤m≤N(k,H) 全部非负推出全程非负。signsExplicit 为对 k!+H+490 迭代七次 x↦2^x，positivity_explicit 取两者合取。H 在塔内，与零点界的位长分析不同。
* recurrenceStep(a,w) 为 w.tail 后接 zipWith 乘积之和，按时间正序相乘；listRecurrence 是迭代 m 次的 headD 0。IsSimpleList 要求长度相等以及上述可分性、非零常数项。positivityDecision 存在全域可计算布尔函数，正确性仅在 IsSimpleList 上要求，真当且仅当所有自然数指标非负。两个空列表亦应按源码总函数解释。
* Statement 合取依源码顺序为 SkolemDecidable、SkolemZeroSet、skolemBound_explicit、computable_skolemExplicit、positivityDecision、skolemZerosPeriodic_explicit、positivity_explicit。statement 只声明这个合取。coRP 推导只借用第三项。skolemExplicit 的代数分解见 THEOREM_DAG.md。

## SkolemPositivity

IsLinearRecurrence、recurrenceCharPoly、torsionBound、skolemPeriod、recurrenceStep、listRecurrence、IsSimpleList 在本命名空间重新定义，取同样的正序列表或正序向量约定。expPolySum 在任意域上对有限指标求 Σ Q_i(k)β_i^k。以下分类在复数上使用该和。

* IsRecurrence(k,H,a,u) 要求正序递推恒等式、特征多项式常数项非零及上述两组高度限制，允许重根。IsRecList 要求等长和非零常数项。IsClassForm(u,L,r,β,Q) 要求底数两两不同、每个底数非零、每个多项式非零且对所有自然数 m 有 u[Lm+r]=ΣQ_i(m)β_i^m。s=0 的空和可表示恒零子列。
* dominantModulus 是底数范数的最大值（空集取 0），dominantIndices 是取到它的指标。dominantPart(x,m) 是这些项 Q_i(x)β_i^m 之和的实部，x 为任意实数、m 为自然数。dominantDegree 是这些多项式 natDegree 的最大值（空集取 0）；dominantLead(m) 在同一和中把每个 Q_i(x) 换成其 dominantDegree 次系数。dominantCount 求 Σ_dom(deg Q_i+1)。
* IsStableClass 要求存在实 X 使对所有实 x≥X、所有自然数 m，dominantPart(x,m)≥0。IsOscillatingClass 要求至少一个自然数 m 的 dominantLead(m)<0。IsCriticalClass(c) 要求存在单位复数 l,z 及实数 A,B,C，A>0 且 0<|B|<cA，对所有 x,m 主部恒为 ρ^m[(Ax+C)(1−Re(l^m/z))+B Im(l^m/z)]，其中 ρ 是 dominantModulus。IsTameClass 是 stable、oscillating、count≤5、count=7、或 count=6 且不满足 critical(7) 这五项的析取。
* ClassesSatisfy(P,k,u) 对所有 r<L=skolemPeriod(k)、所有 s,β,Q，只要为该类的形且 s>0 就要求 P(s,β,Q)。量词覆盖每一种表示。ClassFormExists 在每个有效 k,H,a,u 的每个 r 上保证至少一种表示；ClassFormCount 对每一种表示要求 Σ_all(deg Q_i+1)≤k，含非主导项。
* SignThresholdWith(N) 对每个有效 k,H,a,u、每个 r 和每个非空类表示，对所有 m≥N(k,H) 要求严格乘积 u[Lm+r]·dominantPart(m,m)>0。SignThresholdEffective 存在统一二元可计算的 N。
* ClassDichotomyWith(P,N,N') 在同样的全称量词、非空表示和额外 P 条件下给出析取。第一支从 N(k,H) 起全非负。第二支既有 N(k,H)≤m≤N'(k,H) 的负项，又对每个 M 有 m≥M 的负项。ClassDichotomyEffective 要求存在统一的两个可计算界；没有另加一个对所有输入的 N'≥N 条件。
* PositivityDecisionOn(P) 和 UltimatePositivityDecisionOn(P) 各存在一个全域可计算布尔函数，在 IsRecList 且 ClassesSatisfy(P,...) 的输入上分别判定所有项非负和最终非负。最终非负指存在自然数阈值，此后每项非负。
* PositivityStableOrOscillating 和 PositivityTame 各自合取上述有效二分及两项判定，对应 P 分别取 stable∨oscillating 和 tame。PositivitySimpleDominant 取 P 为 dominantDegree=0，只要求两项判定。PositivityOrderFive 统一给出两个可计算函数，对每个有效列表且长度≤5 的输入判定两个性质。
* simpleListDominant 从 IsSimpleList 推出 IsRecList 和所有非空类的 dominantDegree=0。positivitySimple 与 ultimatePositivitySimple 各自在简单列表上要求相应的布尔判定器。
* Statement 依序合取 ClassFormExists、ClassFormCount、SignThresholdEffective、PositivityStableOrOscillating、PositivityTame、PositivitySimpleDominant、PositivityOrderFive、simpleListDominant、positivitySimple、ultimatePositivitySimple。statement 的占位证明不能验证任何一个新分量。

原始声明与二手解读可逐条对照。https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#st-SkolemProblem
