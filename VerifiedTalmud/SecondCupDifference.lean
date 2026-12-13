import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 22a:15-16. Zeira attributes two offerings to Resh Lakish and one to Yoḥanan for two cups taken in separate lapses.
MODEL: Count independent repetitions and allow additional agreed first-cup cases. Preserve the common initial unit.
-/
namespace Talmud.SecondCupDifference
open Catalog

def test (v : Person) (pairs singles count : Nat) := v=«rabbi-shimon-b-lakish» ∧ count=2*pairs+singles ∨ v=«rabbi-yochanan-b-napacha» ∧ count=pairs+singles

theorem criterion (p s a b : Nat) (_h : test «rabbi-shimon-b-lakish» p s a) (_k : test «rabbi-yochanan-b-napacha» p s b) :
    a-b=p ∧ 2*b-a=s := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a b : Nat) :
    (∃ p s, test «rabbi-shimon-b-lakish» p s a ∧ test «rabbi-yochanan-b-napacha» p s b) ↔ b≤a ∧ a≤2*b := by
  constructor
  · rintro ⟨p,s,h,k⟩
    simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> omega
  · intro h
    exact ⟨a-b,2*b-a,by simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] <;> omega,by simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] <;> omega⟩

end Talmud.SecondCupDifference
