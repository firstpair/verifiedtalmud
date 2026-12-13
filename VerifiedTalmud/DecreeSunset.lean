import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 3:5:13. Rabbi Jeremiah proposes expiry when the rationale disappears. Rabbi Yose requires formal rescission.
MODEL: Model expiry under the two proposed conditions after loss of rationale and before any later repeal.
-/
namespace Talmud.DecreeSunset
open Catalog

def test (v : Person) (a r x : Nat) := v=«rabbi-yirmeyah» ∧ (a≤x ∧ x<r)

theorem criterion (a r x : Nat) (h : test «rabbi-yirmeyah» a r x) :
    a<r ∧ x-a<r-a := by
  simp [test] at * <;> grind

theorem boundary (a r : Nat) :
    (∃ x, test «rabbi-yirmeyah» a r x) ↔ a<r := by
  constructor
  · rintro ⟨x,h⟩
    exact (criterion a r x h).1
  · intro h
    exact ⟨a,by simp [test,h]⟩

end Talmud.DecreeSunset
