import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 23b:6. Abaye reconciles the sealed barrel rulings by timing relative to opening the stores.
MODEL: Assume a sealed vessel and no separate identification. The opening date is the first instant of the later regime.
-/
namespace Talmud.SealedStorehouses
open Catalog

def returnRequired (v : Person) (opening find : Nat) :=
  v=«abaye» ∧ find<opening

theorem bound (a b : Nat) :
    (∃ t, returnRequired «abaye» t a ∧ ¬returnRequired «abaye» t b) ↔ a<b := by
  constructor
  · rintro ⟨t,h,k⟩; simp [returnRequired] at *; omega
  · intro h; exact ⟨b,by simp [returnRequired,h]⟩

theorem unique (t a : Nat) :
    returnRequired «abaye» t a ∧ ¬returnRequired «abaye» t (a+1) ↔ t=a+1 := by
  simp [returnRequired]; omega

end Talmud.SealedStorehouses
