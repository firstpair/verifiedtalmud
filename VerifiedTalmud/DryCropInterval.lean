import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 14a:8. Abbahu identifies onions and Egyptian beans as the test case.
MODEL: Count whole days without water immediately before New Year. Compare the old-year criterion for these crops only.
-/
namespace Talmud.DryCropInterval
open Catalog

def previous (v : Person) (days : Nat) :=
  v=«rabbi-abahu» ∧ 30≤days

theorem needed (n k : Nat) :
    previous «rabbi-abahu» (n+k) ↔ 30-n≤k := by
  simp [previous]; omega

theorem uncertain (l u : Nat) :
    (∃ x y, l≤x ∧ y≤u ∧ x≤y ∧ ¬previous «rabbi-abahu» x ∧ previous «rabbi-abahu» y) ↔ l≤29 ∧ 30≤u := by
  constructor
  · rintro ⟨x,y,h,k,p,a,b⟩; simp [previous] at *; omega
  · intro h; exact ⟨29,30,h.1,h.2,by decide,by simp [previous],by simp [previous]⟩

end Talmud.DryCropInterval
