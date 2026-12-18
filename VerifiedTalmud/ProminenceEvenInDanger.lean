import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 92b:15–16. The flag says whether there is danger. The school of Rabbi Eliezer ben Ya’akov forbids it either way. The three men kept their distinguished garments even when bound for the furnace, a time of danger. -/
namespace Talmud.ProminenceEvenInDanger
open Catalog

def paragraph15 : List String := ["תני", "דבי", "רבי", "אליעזר", "בן", "יעקב", "אפילו", "בשעת", "הסכנה", "לא", "ישנה", "אדם", "את", "עצמו", "מן", "הרבנות", "שלו", "שנאמר", "(דניאל", "ג,", "כא)", "באדין", "גבריא", "אלך", "כפתו", "בסרבליהון", "פטשיהון", "וכרבלתהון", "וגו'"]
def paragraph16 : List String := ["אמר", "רבי", "יוחנן"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayDemean2342 (danger : Bool) : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «school-eliezer-ben-yaakov-sanhedrin» then decide ((words.drop 1).take 5 = ["דבי", "רבי", "אליעזר", "בן", "יעקב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «school-eliezer-ben-yaakov-sanhedrin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 11 = ["אפילו", "בשעת", "הסכנה", "לא", "ישנה", "אדם", "את", "עצמו", "מן", "הרבנות", "שלו"]) ∧
    (mayDemean2342 d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «school-eliezer-ben-yaakov-sanhedrin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 7 = ["באדין", "גבריא", "אלך", "כפתו", "בסרבליהון", "פטשיהון", "וכרבלתהון"]) ∧
    (mayDemean2342 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProminenceEvenInDanger
