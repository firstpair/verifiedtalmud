import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 4:4:2. Yohanan from the house of Levi distinguishes shops by opening direction. Use the corrected reading חנויות.
MODEL: Partition the shops with doors into inward only, outward only and both.
-/
namespace Talmud.ShopOpenings
open Catalog

def sold (v : Person) (inside both : Nat) :=
  if v=«rabbi-yochanan-b-napacha» then inside+both else inside

theorem complement (a b c : Nat) :
    a+b+c-sold «rabbi-yochanan-b-napacha» a c=b := by
  simp [sold]; omega

theorem reorient (a b c k : Nat) (h : k≤b) :
    sold «rabbi-yochanan-b-napacha» a (c+k) + (b-k) = a+b+c ∧
    sold «rabbi-yochanan-b-napacha» a (c+k) - sold «rabbi-yochanan-b-napacha» a c=k := by
  simp [sold]; omega

end Talmud.ShopOpenings
