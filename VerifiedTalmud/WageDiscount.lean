import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 77a:12-13. Huna son of Natan explains why an original one-dinar concession need not be repeated when market wages fall.
MODEL: Scale the concession to d dinars. Current market price equals the agreed rate. Compare repeat deduction with the workers’ response.
-/
namespace Talmud.WageDiscount
open Catalog

def wage (v : Option Person) (original d : Nat) :=
  original-d-(if v=some «rav-huna-b-rav-natan» then 0 else d)

theorem gap (p d : Nat) (h : 2*d≤p) :
    wage (some «rav-huna-b-rav-natan») p d - wage none p d=d ∧ wage none p d+2*d=p := by
  simp [wage]; omega

theorem floorCase (p d : Nat) (h : d<p) :
    wage none p d=0 ∧ 0<wage (some «rav-huna-b-rav-natan») p d ↔ p≤2*d := by
  simp [wage]; omega

end Talmud.WageDiscount
