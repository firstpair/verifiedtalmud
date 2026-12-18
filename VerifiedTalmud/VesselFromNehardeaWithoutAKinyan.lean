import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 14b:1. The flags mark that the agents performed an act of acquisition and that the owners asked for one. Had the agents made the kinyan, they would keep the vessel. The owners asked for a kinyan and the agents refused, so the owners demanded the vessel back. -/
namespace Talmud.VesselFromNehardeaWithoutAKinyan
open Catalog

def words : List String := ["אמר", "להו", "לר'", "דוסתאי", "ב\"ר", "ינאי", "ולר'", "יוסי", "בר", "כיפר", "בהדי", "דאתיתו", "אתיוה", "ניהלי", "אזול", "יהביה", "ניהליה", "אמרי", "להו", "נקני", "מינייכו", "אמרי", "להו", "לא", "אמרי", "להו", "אהדריה", "ניהלן"]

abbrev keepsVessel (agentsMadeKinyan ownersAsked : Bool) : Bool := agentsMadeKinyan || !ownersAsked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dostai-b-r-yannai» then decide ((words.drop 3).take 1 = ["דוסתאי"]) else
  if p = «rabbi-yose-b-kippar» then decide ((words.drop 7).take 3 = ["יוסי", "בר", "כיפר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-achai-b-yoshiah» then decide ((words.drop 0).take 2 = ["אמר", "להו"]) else
  false

theorem textualCase (a : Bool) :
    (participant «rabbi-achai-b-yoshiah» = true) ∧
    ((inPassage «rabbi-dostai-b-r-yannai» = true ∧
     inPassage «rabbi-yose-b-kippar» = true ∧
     (words.drop 17).take 4 = ["אמרי", "להו", "נקני", "מינייכו"]) ∧
    (keepsVessel true a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (k : Bool) :
    (participant «rabbi-achai-b-yoshiah» = true) ∧
    ((inPassage «rabbi-dostai-b-r-yannai» = true ∧
     inPassage «rabbi-yose-b-kippar» = true ∧
     (words.drop 24).take 4 = ["אמרי", "להו", "אהדריה", "ניהלן"]) ∧
    (keepsVessel false true = false ∧ keepsVessel k false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.VesselFromNehardeaWithoutAKinyan
