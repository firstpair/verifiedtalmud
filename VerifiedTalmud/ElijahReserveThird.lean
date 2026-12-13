import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 70a:10. Elijah addresses Rabbi Natan with a division into food, drink and a reserve in equal thirds.
MODEL: Test exact integral portions in the image alone. No physiological claims or practical advice are inferred.
-/
namespace Talmud.ElijahReserveThird
open Catalog

def test (v : Person) (listener : Person) (capacity food drink : Nat) := v=«elijah» ∧ listener=«rabbi-natan-habavli» ∧ food=drink ∧ food+drink+food=capacity

theorem criterion (c : Nat) :
    (∃ a b, test «elijah» «rabbi-natan-habavli» c a b) ↔ c%3=0 := by
  constructor
  · rintro ⟨a,b,h⟩
    simp [test] at h <;> omega
  · intro h
    exact ⟨c/3,c/3,by simp [test] <;> omega⟩

theorem boundary (c f d : Nat) (_h : test «elijah» «rabbi-natan-habavli» c f d) (x : Nat) :
    f+d+x≤c ↔ x≤d := by
  simp [test,«elijah»,«rabbi-natan-habavli»] at * <;> grind

end Talmud.ElijahReserveThird
