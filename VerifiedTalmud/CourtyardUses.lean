import VerifiedTalmud.Catalog
/-! 5:1:1–2. Only the original partners are modeled, before a sale and with mutual vows. The agreement after physical partition concerns entry. The fixed installations apply here to the common yard only. -/
namespace Talmud.CourtyardUses
open Catalog

inductive Use where | enter | mill | oven | hens deriving DecidableEq
open Use
def access (who : Option Person) (partition : Bool) (u : Use) :=
  u = enter ∧ (partition = true ∨ who = some «rabbi-eliezer-b-yaakov-(i)»)

theorem extra (u : Use) (b : Bool) :
    access (some «rabbi-eliezer-b-yaakov-(i)») b u ∧ ¬ access none b u ↔ u = enter ∧ b = false := by
  cases u <;> cases b <;> unfold access <;> decide

theorem partition (b : Bool) :
    (∀ u, access (some «rabbi-eliezer-b-yaakov-(i)») b u ↔ access none b u) ↔ b = true := by
  constructor
  · intro h
    have f := h enter
    simpa [access] using f
  · rintro rfl u
    simp [access]

theorem useLimit : access (some «rabbi-eliezer-b-yaakov-(i)») false enter ∧
    ¬ access (some «rabbi-eliezer-b-yaakov-(i)») false mill ∧ ¬ access (some «rabbi-eliezer-b-yaakov-(i)») false oven ∧ ¬ access (some «rabbi-eliezer-b-yaakov-(i)») false hens := by
  unfold access
  decide

end Talmud.CourtyardUses
