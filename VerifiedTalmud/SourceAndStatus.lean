import VerifiedTalmud.Catalog

namespace Talmud.SourceAndStatus
open Catalog

/- SOURCE: Niddah 66a:6–7.
MODELING: Model Ulla’s distinction as a local explanation of the ritual classification in the wound case. The origin predicate denotes impurity of the location itself. No practical diagnosis. -/

def account (p : Person) (wound : Prop) (origin : Prop) (impure : Prop) := p=«ulla» ∧ (wound → (impure ↔ origin))

def gamliel (p : Person) (wound : Prop) (impure : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (wound → impure)

theorem requiredPremise (wound : Prop) (origin : Prop) (impure : Prop) : account «ulla» wound origin impure → wound → (gamliel «rabban-shimon-b-gamliel-(ii)» wound impure ↔ origin) := by
  unfold account gamliel at *
  grind

theorem rivalTestimony (wound : Prop) (origin : Prop) (impure : Prop) : account «ulla» wound origin impure → wound → ¬impure → ¬origin ∧ ¬gamliel «rabban-shimon-b-gamliel-(ii)» wound impure := by
  unfold account gamliel at *
  grind

end Talmud.SourceAndStatus
