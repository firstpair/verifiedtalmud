import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 10:6:1-2. Yoḥanan explains replacement as a penalty despite the rule on land.
MODEL: Assume the two stated seizure causes are exclusive. Count required replacements, leaving the separate tax and pledge question open.
-/
namespace Talmud.SeizurePenalty
open Catalog

def replacements (v : Person) (regional personal : Nat) :=
  if v=«rabbi-yochanan-b-napacha» then personal else regional+personal

theorem diagnostic (r p : Nat) :
    replacements «rabbi-yochanan-b-napacha» r p ≠ 0 ∧ replacements «rabbi-yochanan-b-napacha» r p ≠ r+p ↔ r>0 ∧ p>0 := by
  simp [replacements]; omega

theorem recover (r p s q : Nat) (h : r+p=s+q) :
    replacements «rabbi-yochanan-b-napacha» r p < replacements «rabbi-yochanan-b-napacha» s q ↔ s<r := by
  simp [replacements]; omega

end Talmud.SeizurePenalty
