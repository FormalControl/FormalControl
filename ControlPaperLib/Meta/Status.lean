namespace ControlPaperLib.Meta

inductive Domain where
  | Foundations | Stability | Composition | Safety | OptimalControl | RobustAndAdaptive
  | Estimation | CertificateCheckers | DigitalImplementation | Applications | Megatheorems | Meta
  deriving Repr, DecidableEq

inductive EntryKind where
  | core_library | alpha_library | paper | conjecture | comparator
  deriving Repr, DecidableEq

inductive ProofStatus where
  | planned | in_progress | statement_audited | proved
  deriving Repr, DecidableEq

inductive AxiomProfile where
  | standard_only | megatheorems | pending_proof
  deriving Repr, DecidableEq

structure FormalizationMeta where
  id : String
  title : String
  domain : Domain
  kind : EntryKind
  path : String
  status : ProofStatus
  axioms : AxiomProfile
  proof_path : Option String := none
  annotation : Option String := none
  premise_gaps : List String := []
  verified_declarations : List String := []
  audited_declarations : List String := []
  semantic_audit_record : Option String := none
  notes : Option String := none
  references : List String := []
  deriving Repr

/-- Classifies a catalog claim. CI checks its declarations in the kernel. -/
def FormalizationMeta.isKernelVerified (entry : FormalizationMeta) : Bool :=
  entry.status == .proved && entry.axioms != .pending_proof && !entry.verified_declarations.isEmpty

theorem pending_not_verified (entry : FormalizationMeta) :
    ({ entry with status := .in_progress }).isKernelVerified = false := rfl

theorem standard_proof_verified (entry : FormalizationMeta) (decl : String) :
    ({ entry with status := .proved, axioms := .standard_only,
                  verified_declarations := [decl] }).isKernelVerified = true := rfl

end ControlPaperLib.Meta
