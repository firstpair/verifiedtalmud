import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 18a:17. Rabbi Yohanan permits laundering linen during the intermediate days.
MODEL: Test how the linen allowance changes a baseline list of exempt articles without deciding Rava’s unfinished objection.
-/
namespace Talmud.LinenLaundryException
open Catalog

def test (v : Person) (b l p : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((p ↔ b ∨ l))

theorem criterion (b l : Prop) :
    test «rabbi-yochanan-b-napacha» b l True ∧ ¬test «rabbi-yochanan-b-napacha» b False True ↔ l ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (b l p : Prop) (q : test «rabbi-yochanan-b-napacha» b l p) :
    ¬test «rabbi-yochanan-b-napacha» (¬b) l p ↔ ¬l := by
  simp [test] at * <;> grind

end Talmud.LinenLaundryException
