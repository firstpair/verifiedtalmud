import VerifiedTalmud.Catalog

namespace Talmud.SabbathCountCompression
open Catalog

/- SOURCE: Keritot 3a:22–24.
MODELING: Under Rabbi Yohanan's reading one lapse about the day groups known categories of labor into one offering. Compare with counting each distinct performed category separately, at most thirty-nine. -/

def grouped (p : Person) (performed : Nat) (entries : Nat) (others : Nat) (total : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 0<performed ∧ performed≤39 ∧ entries=1 ∧ total=others+entries

theorem rangeOfOvercount (performed : Nat) (entries : Nat) (others : Nat) (total : Nat) : grouped «rabbi-yochanan-b-napacha» performed entries others total → total≤others+performed ∧ others+performed≤total+38 := by
  unfold grouped at *
  grind

theorem extremalHistories (performed : Nat) (entries : Nat) (others : Nat) (total : Nat) : grouped «rabbi-yochanan-b-napacha» performed entries others total → (others+performed=total ↔ performed=1) ∧ (others+performed=total+38 ↔ performed=39) := by
  unfold grouped at *
  grind

end Talmud.SabbathCountCompression
