import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25b:19. Separate the father who transmits Rava’s teaching from the son used to identify him. The word Taḥlifa occurs twice, once in each position. Read through the page turn. The negative formulation excludes Dimi and Abaye as sources of the proof of the first clause. It does not say that the clause itself is false. -/
namespace Talmud.TahlifaAndTheTwoDerivations
open Catalog

def words : List String := ["אמר", "רב", "תחליפא", "אבוה", "דרב", "הונא", "בר", "תחליפא", "משמיה", "דרבא", "קדמייתא", "נמי", "לא", "תיתי"]
def context26ap1 : List String := ["למפשטיה", "לא", "מדרב", "דימי", "ולא", "מדאביי"]


def parentName := words[2]?
def patronymic := words[7]?
def candidates := [«rav-dimi»,«abaye»]

def inPassage (p : Person) : Bool :=
  if p = «rav-tahlifa-father-of-rav-huna» then decide ((words.drop 1).take 3 = ["רב", "תחליפא", "אבוה"]) else
  if p = «rav-huna-b-tahlifa» then decide ((words.drop 4).take 4 = ["דרב", "הונא", "בר", "תחליפא"]) else
  if p = «rava» then decide ((words.drop 8).take 2 = ["משמיה", "דרבא"]) else
  if p = «rav-dimi» then decide ((context26ap1.drop 2).take 2 = ["מדרב", "דימי"]) else
  if p = «abaye» then decide ((context26ap1.drop 4).take 2 = ["ולא", "מדאביי"]) else
  false

theorem fatherAndSon :
    (inPassage «rav-tahlifa-father-of-rav-huna» = true ∧
     inPassage «rav-huna-b-tahlifa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 10 = ["אמר", "רב", "תחליפא", "אבוה", "דרב", "הונא", "בר", "תחליפא", "משמיה", "דרבא"]) ∧
    (parentName = patronymic ∧ parentName = some "תחליפא" ∧ words.count "תחליפא" = 2 ∧ [«rav-tahlifa-father-of-rav-huna»,«rav-huna-b-tahlifa»,«rava»].Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem bothExcluded (p : Person) :
    (inPassage «rav-tahlifa-father-of-rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 6 = ["משמיה", "דרבא", "קדמייתא", "נמי", "לא", "תיתי"]) ∧
    ((p ∉ candidates) ↔ p ≠ «rav-dimi» ∧ p ≠ «abaye») := by
  refine ⟨by decide, ?_⟩
  simp [candidates]

end Talmud.TahlifaAndTheTwoDerivations
