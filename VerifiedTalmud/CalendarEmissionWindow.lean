import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 66a:6-8. Rabbi Yose’s same-day rule is contrasted with a rolling twenty-four hours.
MODEL: Model a day as twenty-four equal units with the end excluded and starting time within that day. This models the ritual classification only, without determining a real calendar boundary.
-/
namespace Talmud.CalendarEmissionWindow
open Catalog

def test (v : Person) (s t : Nat) := v=«rabbi-yose-b-chalafta» ∧ (s<24 ∧ s+t<24)

theorem criterion (s t : Nat) (h : s<24) :
    t<24 ∧ ¬test «rabbi-yose-b-chalafta» s t ↔ 24-s≤t ∧ t<24 := by
  simp [test] at * <;> grind

theorem boundary (s : Nat) (h : s<24) :
    (test «rabbi-yose-b-chalafta» s 23 ↔ s=0) ∧ 24-(24-s)=s := by
  simp [test] at * <;> grind

end Talmud.CalendarEmissionWindow
