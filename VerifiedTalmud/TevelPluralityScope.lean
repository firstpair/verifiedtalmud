import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 5:1:5. The discussion asks whether Reish Lakish and Rabbi Yoḥanan disagree only for Torah-level untithed produce.
MODEL: Test the proposed reconciliation using a strict majority of ordinary produce. Do not decide the later objection.
-/
namespace Talmud.TevelPluralityScope
open Catalog

def test (v : Person) (r : Prop) (x y : Nat) := (v=«rabbi-shimon-b-lakish» ∨ v=«rabbi-yochanan-b-napacha» ∧ r) ∧ x<y

theorem criterion (r : Prop) (x y : Nat) :
    test «rabbi-shimon-b-lakish» r x y ∧ ¬test «rabbi-yochanan-b-napacha» r x y ↔ ¬r ∧ x<y := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (r : Prop) (x y k : Nat) (q : y≤x) :
    test «rabbi-shimon-b-lakish» r x (y+k) ∧ test «rabbi-yochanan-b-napacha» r x (y+k) ↔ r ∧ x-y<k := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.TevelPluralityScope
