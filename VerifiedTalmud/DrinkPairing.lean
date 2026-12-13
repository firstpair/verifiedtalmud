import VerifiedTalmud.Catalog

namespace Talmud.DrinkPairing
open Catalog

/- SOURCE: Pesachim 110b:10–11.
MODELING: Joseph distinguishes adding wine to a beer pair from adding beer to a wine pair. Encode the mnemonic as a strict rank comparison for these mixed cases only. -/

def drinkPairing (p : Person) (pairRank : Nat) (extraRank : Nat) := p=«rav-yosef-b-chiyya» ∧ (pairRank<extraRank)

theorem criterion (pairRank : Nat) (extraRank : Nat) : (drinkPairing «rav-yosef-b-chiyya» pairRank extraRank ∨ drinkPairing «rav-yosef-b-chiyya» extraRank pairRank) ↔ pairRank≠extraRank := by
  unfold drinkPairing at *
  grind

theorem consequence (pairRank : Nat) (extraRank : Nat) (h : drinkPairing «rav-yosef-b-chiyya» pairRank extraRank) : ¬drinkPairing «rav-yosef-b-chiyya» extraRank pairRank := by
  unfold drinkPairing at *
  grind

end Talmud.DrinkPairing
