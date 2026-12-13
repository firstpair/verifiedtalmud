import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 4:14:1-2. The report alternatively attributed to Rabbi Abbahu assigns Caesarea the Judean rule and the other localities Jerusalem’s.
MODEL: Use the alternate transmission only. Test discharge at the heirs’ election with payment, not voluntary departure.
-/
namespace Talmud.CaesareaClause
open Catalog

def test (v : Person) (caesarea willing paid : Prop) := v=«rabbi-abahu» ∧ caesarea ∧ willing ∧ paid

theorem gap (w p : Prop) :
    (test «rabbi-abahu» True w p ∧ ¬test «rabbi-abahu» False w p) ↔ w ∧ p := by
  simp [test] at * <;> grind

theorem insufficient (c w : Prop) :
    (c ∧ w ∧ ¬test «rabbi-abahu» c w False) ↔ c ∧ w := by
  simp [test] at * <;> grind

end Talmud.CaesareaClause
