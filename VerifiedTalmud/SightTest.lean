import VerifiedTalmud.Catalog

namespace Talmud.SightTest
open Catalog
set_option autoImplicit false

def restrict (p : Person) (v e : Prop) := p=«rabbi-yose-b-chalafta» ∧ v ∨ p=«rabbi-yehudah-b-ilai» ∧ e

theorem difference (v e : Prop) : (¬(restrict «rabbi-yose-b-chalafta» v e ↔ restrict «rabbi-yehudah-b-ilai» v e)) ↔ (v ↔ ¬e) := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold restrict at *
  grind

theorem standing (v e : Prop) (x : v → e) : (restrict «rabbi-yose-b-chalafta» v e → restrict «rabbi-yehudah-b-ilai» v e) ∧ ((restrict «rabbi-yehudah-b-ilai» v e ∧ ¬restrict «rabbi-yose-b-chalafta» v e) ↔ e ∧ ¬v) := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold restrict at *
  grind

end Talmud.SightTest
