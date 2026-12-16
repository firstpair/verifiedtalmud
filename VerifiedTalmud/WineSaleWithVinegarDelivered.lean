import VerifiedTalmud.Catalog
/-! 84a:8. The two branches represent buyer and seller under the fixed mismatch. Neither depends on which side gained. The question marker introduces a proposed contrast of Rabbi with the Rabbis. It leaves the attribution open. -/
namespace Talmud.WineSaleWithVinegarDelivered
open Catalog

def words : List String := ["יין", "ונמצא", "חומץ", "שניהן", "יכולין", "לחזור", "בהן:", "לימא", "מתניתין", "רבי", "היא", "ולא", "רבנן", "דתניא"]

abbrev retract130 (buyer : Bool) := [true, false].contains buyer

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 1 = ["רבי"]) else
  false

theorem textualCase (side : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 7 = ["יין", "ונמצא", "חומץ", "שניהן", "יכולין", "לחזור", "בהן:"]) ∧
    (retract130 side = true) := by
  refine ⟨by decide, ?_⟩
  cases side <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 7).take 6 = ["לימא", "מתניתין", "רבי", "היא", "ולא", "רבנן"]) ∧
    ((words.drop 7).take 2 = ["לימא","מתניתין"] ∧ (words.drop 9).take 4 = ["רבי","היא","ולא","רבנן"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineSaleWithVinegarDelivered
