import VerifiedTalmud.Catalog
/-! 91b:4. Compare the four locations of the earlier baraita with the six named below for the residents who forgot to join. Removing the shared entries leaves exactly the two omissions in their textual order. The Gemara takes the omissions as support for assigning the first list to the Rabbis. Test membership only. The two lists disagree precisely on enclosure and alley, so none of the common four discriminates. -/
namespace Talmud.TwoOmissionsInTheListOfDomains
open Catalog

def words : List String := ["דיקא", "נמי", "דלא", "קתני", "קרפף", "ומבוי", "ש\"מ"]
def context91bp6 : List String := ["ור\"ש", "מתיר", "שהיה", "ר'", "שמעון", "אומר", "כל", "זמן", "שהן", "של", "רבים", "ושכחו", "ולא", "עירבו", "גג", "וחצר", "ואכסדרה", "ומרפסת", "וקרפף", "ומבוי", "כולן", "רשות", "אחת", "הן"]
def context91bp2 : List String := ["אבל", "היו", "של", "רבים", "ושכחו", "ולא", "עירבו", "גג", "וחצר", "ואכסדרה", "ומרפסת", "כולן", "רשות", "אחת", "הן"]
def context91bp3 : List String := ["טעמא", "דלא", "עירבו", "הא", "עירבו", "לא", "הא", "מני", "רבנן", "היא"]


inductive Place where
  | roof | yard | portico | balcony | enclosure | alley
  deriving DecidableEq
open Place
def shortList := [roof,yard,portico,balcony]
def longList := shortList ++ [enclosure,alley]

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context91bp6.drop 4).take 2 = ["שמעון", "אומר"]) else
  false

theorem missingPair :
    (inPassage «shimon-bar-yochai» = true ∧
     (context91bp2.drop 7).take 4 = ["גג", "וחצר", "ואכסדרה", "ומרפסת"] ∧
     (words.drop 2).take 4 = ["דלא", "קתני", "קרפף", "ומבוי"]) ∧
    (longList.filter (fun a => !(shortList.contains a)) = [enclosure,alley]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem attribution (a : Place) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context91bp2.drop 7).take 4 = ["גג", "וחצר", "ואכסדרה", "ומרפסת"] ∧
     (context91bp3.drop 6).take 4 = ["הא", "מני", "רבנן", "היא"] ∧
     (words.drop 0).take 7 = ["דיקא", "נמי", "דלא", "קתני", "קרפף", "ומבוי", "ש\"מ"]) ∧
    (shortList.contains a ≠ longList.contains a ↔ a = enclosure ∨ a = alley) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoOmissionsInTheListOfDomains
