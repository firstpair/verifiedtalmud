import VerifiedTalmud.Catalog
/-! 29a:1. The edition describes a knotted rope passing through an eye in the rigging. The opening speaker is outside the fragment. He substitutes a halyard while retaining the eye through which it must pass. -/
namespace Talmud.YohananAndTheShipsRigging
open Catalog

def words : List String := ["כציפורי", "בפי", "הוושט", "רבי", "יוחנן", "אמר", "כפטירי", "בפי", "וושט"]

abbrev images := [("knotted rope","eye"),("halyard","eye")]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["כציפורי", "בפי", "הוושט"]) ∧
    (images.head? = some ("knotted rope","eye")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 6 = ["רבי", "יוחנן", "אמר", "כפטירי", "בפי", "וושט"]) ∧
    (images.getLast? = some ("halyard","eye") ∧ (images.map Prod.snd) = ["eye","eye"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananAndTheShipsRigging
