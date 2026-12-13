import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 40a:4. The proposed distinction between Rabbi Yehuda and Rabbi Jacob concerns retention of forewarned status across a custody change.
MODEL: Model only prior classification and the reset proposed on a change of custody.
-/
namespace Talmud.CustodyStatus
open Catalog

def test (v : Person) (prior change : Prop) := prior ∧ (v=«rabbi-yehudah-b-ilai» ∨ ¬change)

theorem difference (p c : Prop) :
    (test «rabbi-yehudah-b-ilai» p c ∧ ¬(p ∧ ¬c)) ↔ p ∧ c := by
  simp [test] at * <;> grind

theorem stability (p c : Prop) :
    (test «rabbi-yehudah-b-ilai» p c ↔ test «rabbi-yehudah-b-ilai» p (¬c)) ∧ (test «rabbi-yehudah-b-ilai» p c ↔ p) := by
  simp [test] at * <;> grind

end Talmud.CustodyStatus
