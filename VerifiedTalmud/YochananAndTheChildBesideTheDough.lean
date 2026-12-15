import VerifiedTalmud.Catalog
/-! 18b:8–9. The proposed reading of Yoḥanan concerns an opposing presumption. Coordinates record treating the dough as impure and authorization to burn teruma on this evidence. The first coordinate distinguishes their classifications. The second holds fixed the proposed restraint on burning in the preceding question. -/
namespace Talmud.YochananAndTheChildBesideTheDough
open Catalog

def paragraph8 : List String := ["אילימא", "למעוטי", "רובא", "דאיכא", "חזקה", "בהדיה", "דלא", "שרפינן", "עליה", "את", "התרומה", "והא", "אמרה", "ר'", "יוחנן", "חדא", "זימנא"]
def paragraph9 : List String := ["דתנן", "תינוק", "הנמצא", "בצד", "העיסה", "ובצק", "בידו", "רבי", "מאיר", "מטהר", "וחכמים", "מטמאין", "שדרכו", "של", "תינוק", "לטפח"]

def words : List String := paragraph8 ++ paragraph9
abbrev outcomes (sages : Bool) := (sages,false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 24).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 9 = ["רובא", "דאיכא", "חזקה", "בהדיה", "דלא", "שרפינן", "עליה", "את", "התרומה"]) ∧
    (outcomes true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 6 = ["תינוק", "הנמצא", "בצד", "העיסה", "ובצק", "בידו"] ∧
     (words.drop 24).take 5 = ["רבי", "מאיר", "מטהר", "וחכמים", "מטמאין"]) ∧
    ((outcomes false).1 ≠ (outcomes true).1 ∧ (outcomes false).2 = (outcomes true).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YochananAndTheChildBesideTheDough
