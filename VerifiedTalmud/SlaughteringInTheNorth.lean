import VerifiedTalmud.Catalog
/-! 55a:19–20. The first flag marks that they are fit in every direction, the second that a verse is needed; if the most sacred offerings are fit in the north, all the more those fit everywhere, so no verse is needed. He argues one might think the place of the most sacred offerings is not fit for the lesser ones (first flag false); then the north is fit only because the verse “Tent of Meeting” says so. -/
namespace Talmud.SlaughteringInTheNorth
open Catalog

def paragraph19 : List String := ["להכשיר", "את", "כל", "הרוחות", "בקדשים", "קלים", "ק\"ו", "לצפון", "ומה", "קדשי", "קדשים", "שלא", "הוכשרו", "בכל", "הרוחות", "הוכשרו", "בצפון", "קדשים", "קלים", "שהוכשרו", "בכל", "הרוחות", "אינו", "דין", "שהוכשרו", "בצפון"]
def paragraph20 : List String := ["רבי", "אליעזר", "אומר", "לא", "נאמר", "הכתוב", "אלא", "להכשיר", "צפון", "שיכול", "והלא", "דין", "הוא", "ומה", "קדשים", "קלים", "שהוכשרו", "בכל", "הרוחות", "לא", "הוכשר", "מקומן", "אצל", "קדשי", "קדשים", "קדשי", "קדשים", "שלא", "הוכשרו", "אלא", "בצפון", "אינו", "דין", "שלא", "הוכשר", "מקומן", "אצל", "קדשים", "קלים", "ת\"ל", "אהל", "מועד"]

def words : List String := paragraph19 ++ paragraph20
abbrev northFitForLesser (fitEverywhere verseNeeded : Bool) := fitEverywhere || verseNeeded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 26).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 9 = ["קדשים", "קלים", "שהוכשרו", "בכל", "הרוחות", "אינו", "דין", "שהוכשרו", "בצפון"]) ∧
    (northFitForLesser true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 65).take 3 = ["ת\"ל", "אהל", "מועד"]) ∧
    (northFitForLesser false v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SlaughteringInTheNorth
