import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 63a:1-2. Rabbi Akiva’s father-in-law gives him half his property on recognizing him.
MODEL: Model an exact equal division of divisible wealth in common units, not the amount of an actual estate.
-/
namespace Talmud.AkivaGiftDivision
open Catalog

def test (v : Person) (total gift : Nat) := v=«rabbi-akiva» ∧ total=2*gift

theorem balance (t g : Nat) (h : test «rabbi-akiva» t g) :
    t-g=g ∧ g≤t := by
  simp [test] at * <;> omega

theorem possible (t : Nat) :
    (∃ g, test «rabbi-akiva» t g) ↔ t%2=0 := by
  constructor
  · rintro ⟨g,h⟩; simp [test] at h; omega
  · intro h; exact ⟨t/2,by simp [test]; omega⟩

end Talmud.AkivaGiftDivision
