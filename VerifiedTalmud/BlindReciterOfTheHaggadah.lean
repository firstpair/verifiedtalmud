import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 116b:8–9. The first flag marks a blind person. Both were blind and recited for their households, so their houses did not hold the exemption. -/
namespace Talmud.BlindReciterOfTheHaggadah
open Catalog

def paragraph8 : List String := ["אמר", "רב", "אחא", "בר", "יעקב", "סומא", "פטור", "מלומר", "הגדה", "כתיב", "הכא", "בעבור", "זה", "וכתיב", "התם", "(דברים", "כא,", "כ)", "בננו", "זה", "מה", "להלן", "פרט", "לסומא", "אף", "כאן", "פרט", "לסומין"]
def paragraph9 : List String := ["איני", "והאמר", "מרימר", "שאלתינהו", "לרבנן", "דבי", "רב", "יוסף", "מאן", "דאמר", "אגדתא", "בי", "רב", "יוסף", "אמרו", "רב", "יוסף", "מ\"ד", "אגדתא", "בי", "רב", "ששת", "אמרו", "רב", "ששת", "קסברי", "רבנן", "מצה", "בזמן", "הזה", "דרבנן"]

def words : List String := paragraph8 ++ paragraph9
abbrev exempt (blind followsAha : Bool) := blind && followsAha

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 0).take 6 = ["אמר", "רב", "אחא", "בר", "יעקב", "סומא"]) else
  if p = «mareimar» then decide ((words.drop 29).take 2 = ["והאמר", "מרימר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 39).take 6 = ["בי", "רב", "יוסף", "אמרו", "רב", "יוסף"]) else
  if p = «rav-sheshet» then decide ((words.drop 47).take 6 = ["בי", "רב", "ששת", "אמרו", "רב", "ששת"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 5).take 4 = ["סומא", "פטור", "מלומר", "הגדה"]) ∧
    (exempt b true = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 55).take 4 = ["מצה", "בזמן", "הזה", "דרבנן"]) ∧
    (exempt true a = false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BlindReciterOfTheHaggadah
