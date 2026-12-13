import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 42a:3. Rabbi Yitzhak describes equal thirds with one share immediately available.
MODEL: Use indivisible units to test exact division in the maxim only.
-/
namespace Talmud.ThreeWayAllocation
open Catalog

def test (v : Person) (t c l m : Nat) := v=«rabbi-yitzhak» ∧ (c=l ∧ l=m ∧ c+l+m=t)

theorem criterion (t c l m : Nat) (h : test «rabbi-yitzhak» t c l m) :
    3*c=t ∧ l+m=2*c := by
  simp [test] at * <;> grind

theorem boundary (t : Nat) :
    (∃ c, test «rabbi-yitzhak» t c c c) ↔ t%3=0 := by
  constructor
  · rintro ⟨c,h⟩
    have q:=(criterion t c c c h).1
    omega
  · intro h
    exact ⟨t/3,by simp [test] <;> omega⟩

end Talmud.ThreeWayAllocation
