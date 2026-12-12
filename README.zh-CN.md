# FormalControl 与 ControlPaperLib

**控制理论、信息物理系统安全与可认证控制工程的数学基础，在 Lean 4 中逐条机器校验。**

[概览](#概览) · [当前状态](#当前状态) · [设计约定](#设计约定) · [仓库结构](#仓库结构) · [验证模型](#验证模型) · [论文套件](#论文套件milestone-1-与-milestone-2-已验证) · [快速开始](#快速开始) · [文档入口](#文档入口)

<sub>English：[`README.md`](README.md)。英文页为准，两页在同一次提交内维护。</sub>

---

## 概览

控制理论有成熟的数学传统：Lyapunov 稳定性、无源性与小增益、屏障函数、MPC、观测器。但这些结论在工程中往往带着隐含的理想化假设，例如连续时间信号、无限精度的数值，以及不受限的执行器。**FormalControl** 提供一套共享、可复用的 Lean 4 基础，使控制结论可以被精确陈述、一次证明，并显式写明其数字实现与物理假设。

可复用的核心库为 **`ControlPaperLib`**，基于 Lean 4.36.0 与 Mathlib `v4.36.0`，版本分别由 [`lean-toolchain`](lean-toolchain) 与 [`lake-manifest.json`](lake-manifest.json) 固定。

当前实际验证的范围比上述范畴窄，数字在下一节精确给出。

## 当前状态

**`v0.9` — 78 模块核心库覆盖 10/10 科学域、Milestone 1 与 Milestone 2 均已验证、Foundation Catalog 第八批毕业。** 全部数字取自 [`formalization.yaml`](formalization.yaml) 与 [`catalog/domains/`](catalog/README.md)，并由 [`scripts/check_repo.py`](scripts/check_repo.py) 与 [`PROOFS.md`](PROOFS.md)、[`STATEMENTS.md`](STATEMENTS.md) 逐项核对。

- **1,135 条内核验证定理**，分属 **86 个 `proved` 条目**，全部处于 `standard_only` 公理配置（`propext`、`Classical.choice`、`Quot.sound`），零 `sorry`：
  - **核心库 `ControlPaperLib/`**：**78 个 `core_library` 模块**（`CORE-01` 至 `CORE-78`，共 `40,897` 行，**1,106 条**显式公开定理），覆盖全部 **10/10 科学域**加 `Meta`，全部单独登记在 `formalization.yaml` 并逐条通过内核公理审计。`Megatheorems/registry.yaml` 当前含 **0** 条公理。
  - **论文套件**：**8 个 `paper` 条目**，共 **29 条**主定理——Milestone 1 的 `M1-C1` 至 `M1-C4`（**16 条**）与 Milestone 2 的 `M2-C1` 至 `M2-C4`（**13 条**）。
- **12 个 `statement_audited` 条目**（共 **29 个**已审声明），加上上述 86 个已证条目，`formalization.yaml` 共计 **98 个条目**；**20 个陈述文件**（8 个 `Papers/*/Statement.lean`、4 个 `Conjectures/*.lean`、8 个 `ComparatorChallenges/*.lean`）由 [`scripts/statement_hashes.json`](scripts/statement_hashes.json) 做 SHA-256 锁定：
  - **Milestone 2 论文套件**（`M2-C1` 至 `M2-C4`）：四个套件共 **13 条**主命题，均已补 `Proof.lean` 并通过内核验证，登记为 `proved`、`standard_only`；对应 comparator（`COMP-M2-C1` 至 `COMP-M2-C4`）仍为已审待证。
  - **4 个开放猜想**（`Conjectures/`，`CONJ-01` 至 `CONJ-04`，8 个已审声明）与 **8 个 comparator 挑战**（`ComparatorChallenges/`，`COMP-C1` 至 `COMP-C4` 与 `COMP-M2-C1` 至 `COMP-M2-C4`，21 个已审声明）。
- **Foundation Catalog（[`catalog/`](catalog/README.md)）**：初始 **52 个**待形式化条目中已有 **51 条完整毕业**移入 `formalization.yaml`，其中 `Foundations`、`Stability`、`Composition`、`Safety`、`OptimalControl`、`RobustAndAdaptive`、`Estimation`、`CertificateCheckers` 与 `DigitalImplementation` 九个域已 100% 毕业。第八批新增 6 个模块（`CORE-73` 至 `CORE-78`）：Lie 代数秩条件、Nagumo–Haddad 存活性定理、ISS 刻画、Filippov 系统、Zubov 吸引域，以及链式/Brockett/独轮车系统的时变周期镇定。当前目录仅余 **1 个**收窄后的后续条目（**3 条**目标定理），位于 `Applications` 域：`CAT-APP-005`，跟踪 Coron 1992 年对一般 $\mathbb{R}^n$ 无漂移系统的全局镇定存在性定理；三维链式系统、Brockett 积分器与独轮车的显式 $2\pi$-周期光滑镇定已由 `CORE-78` 完整证明。
- **28 个故障注入用例**（20 个静态、8 个内核）验证检查脚本确实会拒绝各类缺陷，由 [`scripts/self_test_ci.py`](scripts/self_test_ci.py) 运行。

## 设计约定

- **开放与互操作。** 许可证为 Apache-2.0。只采用 Apache-2.0、MIT 或 BSD 的上游代码，明确排除 copyleft（例如 GPL-3.0）与非商用或限制 AI 使用的条款。设计上与 [Mathlib](https://github.com/leanprover-community/mathlib4)、[Physlib](https://github.com/leanprover-community/physlib)、[LeanForControl](https://github.com/AnandGokhale/LeanForControl)、[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)、[PDEAtlas / SymLean](https://github.com/lean-dojo/PDEAtlas) 与 [FormalChem](https://github.com/FormalChem/FormalChem) 互补。与 LeanForControl 和 formal-papers 的边界，以及被排除的作品，见 [`ROADMAP.zh-CN.md`](ROADMAP.zh-CN.md)。
- **显式的 `DigitalImplementationAssumptions`。** 采样周期 $T_s$、零阶保持（ZOH）、执行器延迟、输入饱和与测量误差，写成带类型的假设，而不是藏在定义里。事件触发时刻表、均匀量化器与有界丢包也有各自的结构。
- **外部求解器到 Lean 的 `CertificateCheckers`。** 数值搜索（Python、SDP、SOS、QP 求解器寻找 Lyapunov 矩阵、屏障证书或 LMI 见证）不在可信基之内。Lean 4 内核检查精确有理数据：有理 $LDL^\top$、SOS 多项式恒等式与区间算术。
- **严格的内核完整性。** 声称已证明的结果零 `sorry`；对每个已登记定理做传递的 `#print axioms` 审计；陈述文件哈希锁定；故障注入自测；独立的 `ComparatorChallenges/`。`axiom` 只允许出现在 `ControlPaperLib/Megatheorems/`，并须登记。

## 仓库结构

```text
FormalControl/
├── README.md                        英文说明（权威）
├── README.zh-CN.md                  本页
├── ROADMAP.md / ROADMAP.zh-CN.md    路线图
├── LICENSE                          Apache-2.0
├── CITATION.cff
├── AI-POLICY.md                     AI 辅助形式化与语义审查的标准
├── CONTRIBUTING.md
├── formalization.yaml               机器可读的已验证/已审登记表（98 条目，schema 0.4）
├── STATEMENTS.md                    已审陈述、开放猜想与 comparator 的索引
├── PROOFS.md                        内核验证（零 sorry）证明的索引（1,135 条定理）
├── ControlPaperLib/                 可复用的核心库（78 个模块，40,897 行，1,106 条定理）
│   ├── Foundations/                 前向解、离散 RPI、Gronwall、LTI/Gramian、Nagumo、Routh-Hurwitz、极点配置、连续依赖性、多输入 Wonham、Ho-Kalman 最小实现、任意阶 Routh-Hurwitz 与 Liénard-Chipart 判据、Lie 代数秩条件（12 模块）
│   ├── Composition/                 无源性与小增益、Willems 耗散性、L2 增益 HJI/BRL、IDA-PBC、网络循环小增益、Zames L2e 输入输出稳定性（6 模块）
│   ├── Stability/                   Lyapunov/ISS/ADT、Barbalat 引理、CLF 与 Sontag 公式、有限/固定时间稳定、ISS 刻画、Filippov 系统、Zubov 吸引域（7 模块）
│   ├── Safety/                      控制仿射 CBF、最大输出容许集、受控不变核、高阶 CBF、上鞅屏障证书、Nagumo–Haddad 存活性（6 模块）
│   ├── OptimalControl/              有限时域 Bellman/MPC/LQR、折扣动态规划（VI/PI）、LQR 裕度与逆最优性、经济 MPC、基于参数化 QP 的显式 MPC、HJB 动态规划与 Crandall-Ishii-Lions 粘性解比较定理（6 模块）
│   ├── RobustAndAdaptive/           S-procedure/多胞 LMI/圆判据、滑模控制、模型参考自适应控制 MRAC、正则形滑模面极点配置、Kharitonov 区间稳定性、持续激励逆命题、结构奇异值、Youla 参数化（8 模块）
│   ├── Estimation/                  Luenberger 观测器与分离原理、Thau/Rajamani Lipschitz 与圆判据观测器、移动时域估计、间歇观测 Kalman 滤波、高增益观测器、扩展 Kalman 滤波（6 模块）
│   ├── CertificateCheckers/         有理 LDL^T/区间/SOS 核心、矩阵 LMI 检查器、Gram SOS、有理与谱范数 Gram 子空间投影、多项式 SOS Lyapunov/屏障证书、Krawczyk 包围（7 模块）
│   ├── DigitalImplementation/       ZOH/延迟/饱和/误差、事件/量化/丢包、精确 ZOH 离散化、Artstein 预测反馈、数据率定理、时滞稳定性、ZOH 谱可控性、L2 预测反馈、基于近似离散模型的采样数据镇定、有界控制镇定（10 模块）
│   ├── Applications/                CSTR/微电网/Brockett/升压基准、机械臂 PD、车队弦稳定、网络共识、摇摆方程、谱间隙共识、SO(3) 姿态镇定障碍、车队 L1/频域弦稳定、链式/Brockett/独轮车系统的时变周期镇定（9 模块）
│   ├── Megatheorems/                已登记的上游公理（registry.yaml 当前含 0 条公理）
│   └── Meta/                        域、条目类型、状态与公理配置的类型化枚举（1 模块）
├── ControlPaperLibAlpha/            孵化命名空间，稳定核心不得导入
├── Papers/                          逐篇论文的 Statement.lean 与 Proof.lean（8 个已证套件：M1-C1 至 M1-C4、M2-C1 至 M2-C4）
├── Conjectures/                     控制理论中的开放问题陈述（4 文件）
├── ComparatorChallenges/            供独立重证的自包含陈述（8 文件）
├── annotations/                     每个论文条目的假设、前提缺口、文献与重叠说明
├── catalog/                         Foundation Catalog：剩余 1 个待形式化模块 / 3 目标定理（初始 52 条中 51 条已毕业）
├── docs/                            架构、验证模型与分域目录文档
└── scripts/                         构建、哈希锁（20 文件）、公理审计与 28 用例故障注入自测
```

### 域与分层

10 个科学域加上 `Megatheorems` 与 `Meta` 两个基础设施命名空间，共 12 个登记域，按 [`catalog/schema.yaml`](catalog/schema.yaml) 与 [`docs/domains.md`](docs/domains.md) 统一分为四层：

| 层 | 域 | 核心模块 | 已证条目 | 已审条目 | 已验证定理 | 目录待形式化模块 |
|---|---|---:|---:|---:|---:|---:|
| **1. 数学与系统基础** | `Foundations` | 12 | 12 | 0 | 142 | 0 |
| | `Composition` | 6 | 7 | 1 | 111 | 0 |
| | `Megatheorems`（基础设施） | 0 | 0 | 0 | 0 | — |
| | `Meta`（基础设施） | 1 | 1 | 0 | 2 | — |
| **2. 核心控制理论** | `Stability` | 7 | 9 | 5 | 97 | 0 |
| | `Safety` | 6 | 7 | 2 | 74 | 0 |
| | `OptimalControl` | 6 | 7 | 1 | 148 | 0 |
| **3. 不确定性、估计与验证** | `RobustAndAdaptive` | 8 | 8 | 0 | 119 | 0 |
| | `Estimation` | 6 | 7 | 1 | 59 | 0 |
| | `CertificateCheckers` | 7 | 8 | 1 | 120 | 0 |
| **4. 数字实现与信息物理应用** | `DigitalImplementation` | 10 | 11 | 1 | 108 | 0 |
| | `Applications` | 9 | 9 | 0 | 155 | 1 |
| **合计** | **10 科学域 + 2 基础设施** | **78** | **86** | **12** | **1,135** | **1** |

## 验证模型

仓库按三个层级验证，每个层级对应一类内容和一种保证。

| 层级 | 位置 | 检查内容 |
|---|---|---|
| **1. 核心库** | `ControlPaperLib/` | `lake build`；源码策略检查（无 `sorry`、`admit`、`axiom`、`unsafe`、`native_decide`）；导入边界；全部 78 个 `core_library` 模块单独登记在 `formalization.yaml`（`status: proved`），1,106 条显式公开定理逐条通过 `standard_only` 传递公理审计 |
| **2. 论文套件与 comparator** | `Papers/<Slug>/`、`ComparatorChallenges/` | 陈述文件的 SHA-256 锁（16 文件）；已证套件 `Proof.lean` 中的定理在内核中以 `standard_only` 重新检查；已审 M2 套件与 comparator 声明检查其存在性与归属模块 |
| **3. 猜想库** | `Conjectures/` | 陈述文件的 SHA-256 锁（4 文件）；声明的存在性与归属模块。没有证明，因此不做公理查询 |

内核检查只说明证明确实构造了该类型，不说明该类型就是想要的控制命题。定义是否退化、假设是否过强，需要独立的语义审查，见 [`AI-POLICY.md`](AI-POLICY.md) 与 [`docs/verification.md`](docs/verification.md)。

## 论文套件（Milestone 1 与 Milestone 2 已验证）

Milestone 1 交付四个互不重叠的已证方向；Milestone 2 的四个套件先经跨模型语义审查与 SHA-256 锁定，随后补齐 `Proof.lean` 并通过内核验证。每个套件的已验证定理为其主命题名加 `_proved` 后缀，逐条列于 [`PROOFS.md`](PROOFS.md)，全部已登记声明见 [`STATEMENTS.md`](STATEMENTS.md)。

| ID | 套件 | 范围 | 数量 | 状态 |
|---|---|---|---:|---|
| `M1-C1` | `Papers/SampledDataCBF` | 带延迟与饱和的采样数据（ZOH）非线性 CBF：采样间前向不变性，以及临界采样周期的违反反例 | 3 条定理 | `proved`（`standard_only`） |
| `M1-C2` | `Papers/CompositionalStability` | port-Hamiltonian 斜对称互联、负反馈无源性，以及非线性 ISS 小增益定理 | 4 条定理 | `proved`（`standard_only`） |
| `M1-C3` | `Papers/CertifiedEngineering` | 有理 $LDL^\top$、SOS 与区间证书检查器，应用于放热 CSTR 热失控安全（与 `FormalChem` 的联合基准）、微电网下垂 LMI 稳定性与机器人避障安全滤波器 | 4 条定理 | `proved`（`standard_only`） |
| `M1-C4` | `Papers/ClassicalObstructions` | 非完整系统的 Brockett 光滑镇定必要条件与三维 Aizerman 反例。连续 Brockett 障碍以 `BrouwerInwardSurjectivity` 为显式前提，C¹ 可逆线性化障碍与 Aizerman 反例无条件成立 | 5 条定理 | `proved`（`standard_only`） |
| `M2-C1` | `Papers/EventTriggeredControl` | 事件触发控制：一致最小事件间隔（MIET）与 Zeno 排除、事件间指数与 ISS 稳定性，以及零阈值 Zeno 累积反例 | 3 条定理 | `proved`（`standard_only`） |
| `M2-C2` | `Papers/ObserverSafetySeparation` | 测量噪声、均匀量化与有界丢包下的观测器-控制器安全分离，以及裕度不足导致的安全违反反例 | 3 条定理 | `proved`（`standard_only`） |
| `M2-C3` | `Papers/SwitchedAverageDwellTime` | 切换系统平均驻留时间指数稳定性、双 Hurwitz 模态快速切换失稳反例与可认证升压变换器 | 3 条定理 | `proved`（`standard_only`） |
| `M2-C4` | `Papers/RobustTubeMPC` | 离散时间鲁棒 tube MPC：RPI 收缩与递归可行性、名义 Lyapunov 下降与终极界、不收缩约束下的违反反例，以及有理认证双积分器 | 4 条定理 | `proved`（`standard_only`） |

四个开放猜想为 Blondel–Tsitsiklis 静态输出反馈复杂度、齐次多项式 Lyapunov 次数与 SOS 逆命题、联合谱半径有限性，以及 CLF-CBF 相容性。它们只是被精确陈述的问题，不表明其真假。各域已有内容与假设见 [`docs/domains.md`](docs/domains.md)。

## 快速开始

```bash
lake exe cache get                      # 获取预编译的 Mathlib v4.36.0
bash scripts/build_all.sh               # 构建 ControlPaperLib 及其余有源码的库
python3 -B scripts/check_repo.py        # 哈希锁、卫生检查、目录、源码策略、索引、内核审计
python3 -B scripts/self_test_ci.py      # 故障注入自测
```

需要 [`elan`](https://github.com/leanprover/elan) 与带 `PyYAML` 的 Python 3。各项检查拒绝什么、不能证明什么，见 [`docs/verification.md`](docs/verification.md)。

## 文档入口

- [`docs/README.md`](docs/README.md)：阅读路径与各页索引。
- [`docs/architecture.md`](docs/architecture.md)：分层、两个支柱、目录模式、公理管理。
- [`docs/verification.md`](docs/verification.md)：构建与审计命令，以及检查的能力边界。
- [`docs/domains.md`](docs/domains.md)：12 个域的模块、已登记结果与假设。
- [`catalog/README.md`](catalog/README.md)：Foundation Catalog（覆盖 `Applications` 域的剩余 1 个待形式化经典控制模块、3 条目标定理；初始 52 条中已有 51 条完整毕业）。
- [`ROADMAP.zh-CN.md`](ROADMAP.zh-CN.md)：现状、计划，以及采用外部工作的条件。
- [`AI-POLICY.md`](AI-POLICY.md)、[`CONTRIBUTING.md`](CONTRIBUTING.md)：完整性规则与贡献范围。

## 相关仓库

- **配套的组合式控制器引擎**：[FormalControl/FormalControlGen](https://github.com/FormalControl/FormalControlGen)
- **姊妹项目（化学基础）**：[FormalChem/FormalChem](https://github.com/FormalChem/FormalChem) 与 [FormalChem/FormalChemGen](https://github.com/FormalChem/FormalChemGen)

## 许可证

依据 **Apache License 2.0** 发布，见 [`LICENSE`](LICENSE)。

