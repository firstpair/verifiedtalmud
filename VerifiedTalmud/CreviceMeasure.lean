import VerifiedTalmud.Catalog

namespace Talmud.CreviceMeasure
open Catalog
set_option autoImplicit false

def objection (p : Person) (d : Nat) (w : Prop) := 10≤d ∧ (p=«rav-pappa» ∨ p=«mar-ukva-b-chama» ∧ w)

theorem difference (d : Nat) (w : Prop) : (objection «rav-pappa» d w ∧ ¬objection «mar-ukva-b-chama» d w) ↔ 10≤d ∧ ¬w := by
  have distinct : «rav-pappa» ≠ «mar-ukva-b-chama» := by decide
  unfold objection at *
  grind

theorem water (d : Nat) (x : objection «rav-pappa» d False) : objection «mar-ukva-b-chama» d True ∧ ¬objection «mar-ukva-b-chama» d False ∧ objection «rav-pappa» d True := by
  have distinct : «rav-pappa» ≠ «mar-ukva-b-chama» := by decide
  unfold objection at *
  grind

end Talmud.CreviceMeasure
