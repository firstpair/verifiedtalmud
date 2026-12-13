import VerifiedTalmud.Catalog

namespace Talmud.MorningCorrection
open Catalog
set_option autoImplicit false

def lesson (p : Person) (m e : Prop) := (p=«rav» ∧ m ∨ p=«levi-b-sisi» ∧ ¬m) ∧ (e ↔ ¬m)

theorem conflict (m n e b : Prop) (x : lesson «rav» m e) (y : lesson «levi-b-sisi» n b) : (m ↔ ¬n) ∧ (e ↔ ¬b) := by
  have distinct : «rav» ≠ «levi-b-sisi» := by decide
  unfold lesson at *
  grind

theorem unique_report (m e : Prop) : (lesson «rav» m e ∨ lesson «levi-b-sisi» m e) ↔ (m ↔ ¬e) := by
  have distinct : «rav» ≠ «levi-b-sisi» := by decide
  unfold lesson at *
  grind

end Talmud.MorningCorrection
