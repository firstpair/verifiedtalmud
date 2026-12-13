import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 3:5:11. Yoḥanan asks why a remaining portion would not disappear into the majority. Resh Lakish answers that it is marked.
MODEL: Track only the majority objection in a positive remainder. Marking distinguishes the portions throughout further separation.
-/
namespace Talmud.DoughMarkingMajority
open Catalog

def test (v : Person) (respondent : Person) (marked : Prop) (total setAside : Nat) := v=«rabbi-yochanan-b-napacha» ∧ respondent=«rabbi-shimon-b-lakish» ∧ ¬marked ∧ setAside<total ∧ total-setAside<setAside

theorem criterion (t s : Nat) :
    test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» False t s ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» True t s ↔ t<2*s ∧ s<t := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (t s : Nat) (_h : s+1<t) :
    ¬test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» False t s ∧ test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» False t (s+1) ↔ t=2*s ∨ t=2*s+1 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.DoughMarkingMajority
