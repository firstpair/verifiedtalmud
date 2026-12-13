import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 2:1:2-3. Rabbi Yohanan reports the analogy for Great Heave and the discussion distinguishes the heave of the tithe.
MODEL: Test the pure-for-impure and proximity restrictions for Great Heave and the exceptions for the heave of the tithe. Address initial authorization only. Let t select the latter, p the mixed-purity direction and c proximity.
-/
namespace Talmud.HeaveAsymmetricTeaching
open Catalog

def test (v : Person) (t p c : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (t ∨ (¬p ∧ c))

theorem criterion (p c : Prop) :
    test «rabbi-yochanan-b-napacha» True p c ∧ ¬test «rabbi-yochanan-b-napacha» False p c ↔ p ∨ ¬c := by
  simp [test] at * <;> grind

theorem boundary (t p : Prop) :
    test «rabbi-yochanan-b-napacha» t p True ∧ ¬test «rabbi-yochanan-b-napacha» t p False ↔ ¬t ∧ ¬p := by
  simp [test] at * <;> grind

end Talmud.HeaveAsymmetricTeaching
