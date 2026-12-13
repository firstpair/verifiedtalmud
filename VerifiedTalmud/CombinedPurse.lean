import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 8b:18. Abaye describes two charity purses replaced by one after Shmuel’s instruction to Taḥalifa bar Avdimi.
MODEL: Hypothetical costs of local and visiting recipients. Model freely transferable funds only for a comparison of coverage.
-/
namespace Talmud.CombinedPurse
open Catalog

def enough (v : Person) (a b x y : Nat) :=
  v=«shmuel-(amora)» ∧ x+y≤a+b

theorem compensation (a b x y : Nat) (h : a<x) :
    enough «shmuel-(amora)» a b x y ↔ y+(x-a)≤b := by
  simp [enough]; omega

theorem separation (a b : Nat) :
    (∃ x y, enough «shmuel-(amora)» a b x y ∧ a<x) ↔ 0<b := by
  constructor
  · rintro ⟨x,y,h,k⟩; simp [enough] at h; omega
  · intro h; exact ⟨a+1,0,by simp [enough]; omega,by omega⟩

end Talmud.CombinedPurse
