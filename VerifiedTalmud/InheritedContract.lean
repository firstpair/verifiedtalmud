import VerifiedTalmud.Catalog

namespace Talmud.InheritedContract
open Catalog

/- SOURCE: Ketubot 97b:9.
MODELING: Model Ulla’s daughter or sister construction for the desirability rationale, leaving other grounds for avoiding court open. -/

def scope (p : Person) (heir : Prop) (daughter : Prop) (sister : Prop) := p=«ulla» ∧ heir ∧ (daughter ∨ sister)

def support (heir : Prop) (concern : Prop) := heir ∧ concern

theorem remainingObjection (heir : Prop) (daughter : Prop) (sister : Prop) (concern : Prop) : (daughter ∨ sister → concern) → heir → ¬support heir concern → ¬scope «ulla» heir daughter sister := by
  unfold scope support at *
  grind

theorem witnessNarrowing (heir : Prop) (daughter : Prop) (sister : Prop) : ¬sister → (scope «ulla» heir daughter sister ↔ heir ∧ daughter) := by
  unfold scope at *
  grind

end Talmud.InheritedContract
