import VerifiedTalmud.Catalog
/-! 64a:10. The attribution ends the page. The explanation of the empty-handed circuit begins on 64b. Assume the sequence supplied on 64b, where the handoff occurs only at the southwest corner. -/
namespace Talmud.YohananOnCirclingBeforeReceivingWine
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן"]

abbrev carries131 (receivedAt stage : Nat) := receivedAt ≤ stage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) ∧
    (words.drop 1 = ["רבי","יוחנן"] ∧ words.take 1 = ["אמר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s corner : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) ∧
    (s < corner → ¬ carries131 corner s) := by
  refine ⟨by decide, ?_⟩
  unfold carries131; omega

end Talmud.YohananOnCirclingBeforeReceivingWine
