import VerifiedTalmud.Catalog

namespace Talmud.ConfessionSequence
open Catalog
set_option autoImplicit false

def initials (p : Person) (supplied : Prop) :=
  p = «king-david» ∨ p = «daniel» ∨ (p = «king-solomon» ∧ supplied)

theorem independent (s : Prop) :
    (initials «king-david» s ∧ initials «daniel» s) ∧
    (initials «king-solomon» s ↔ s) := by
  simp [initials, show «king-solomon» ≠ «king-david» by decide,
    show «king-solomon» ≠ «daniel» by decide]

theorem difference (p : Person) :
    (initials p True ∧ ¬initials p False) ↔ p = «king-solomon» := by
  have a : «king-solomon» ≠ «king-david» := by decide
  have b : «king-solomon» ≠ «daniel» := by decide
  unfold initials
  grind

end Talmud.ConfessionSequence
