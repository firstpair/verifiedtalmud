import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 67a:12-13. Shmuel’s separate valley entrance can take priority despite frequent alley use.
MODEL: Model the four-by-four example as a rectangular lower bound for the stated sufficient condition. Restrict to exclusive valley access.
-/
namespace Talmud.ValleyEntrance
open Catalog

def test (v : Person) (a b : Nat) := v=«shmuel-(amora)» ∧ 4≤a ∧ 4≤b

theorem limit (a b : Nat) (h : test «shmuel-(amora)» a b) (k : a+b≤8) :
    a=b ∧ a=4 := by
  simp [test] at * <;> omega

theorem reframe (a b : Nat) :
    (∃ c d, c+d=a+b ∧ test «shmuel-(amora)» c d) ↔ 8≤a+b := by
  constructor
  · rintro ⟨c,d,e,h⟩; unfold test at h; omega
  · intro h; exact ⟨4,a+b-4,by omega,by simp [test]; omega⟩

end Talmud.ValleyEntrance
