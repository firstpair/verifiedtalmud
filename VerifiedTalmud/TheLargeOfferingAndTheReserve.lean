import VerifiedTalmud.Catalog
import VerifiedTalmud.EightyLoavesAndReserveIntent
/-! 50b:1. The aligned continuation of 50a:13–15 identifies the other sage as Rabbi Yoḥanan. Without instructions, he understands one eighty-loaf offering, with the same result as explicitly conditioning forty on all eighty. Compare all three instructions from Rabbi Zeira’s distinction. Explicit designation of forty and the explicit all-or-none condition remove the disagreement. -/
namespace Talmud.TheLargeOfferingAndTheReserve
open Catalog

def words : List String := ["ומ\"ס", "לקרבן", "גדול", "קא", "מכוין"]

open Talmud.EightyLoavesAndReserveIntent
abbrev large1423 := countLoaves false
abbrev reserve1423 := countLoaves true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 1 = ["ומ\"ס"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["ומ\"ס", "לקרבן", "גדול", "קא", "מכוין"]) ∧
    (large1423 .silent = large1423 .allOrNone ∧ large1423 .silent = 0 ∧ reserve1423 .silent = 40) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Instruction) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 4 = ["לקרבן", "גדול", "קא", "מכוין"]) ∧
    (reserve1423 i = large1423 i + 40 ↔ i = .silent) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheLargeOfferingAndTheReserve
