import VerifiedTalmud.Catalog
/-! 12b:6–7. The first flag marks offerings of lesser sanctity, the second Rabbi Yose HaGelili’s view that they are the owner’s property. The verse includes offerings of lesser sanctity, because they are the owner’s property. -/
namespace Talmud.LesserOfferingsAreTheOwnersProperty
open Catalog

def paragraph6 : List String := ["מאן", "תנא", "א\"ר", "יוחנן", "בקדשים", "קלים", "ואליבא", "דר'", "יוסי", "הגלילי", "דאמר", "ממון", "בעלים", "הוא"]
def paragraph7 : List String := ["דתניא", "(ויקרא", "ה,", "כא)", "ומעלה", "מעל", "בה'", "לרבות", "קדשים", "קלים", "שהן", "ממונו", "דברי", "ר'", "יוסי", "הגלילי"]

def words : List String := paragraph6 ++ paragraph7
abbrev ownersProperty (lesserSanctity galileanView : Bool) : Bool := lesserSanctity && galileanView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["יוחנן", "בקדשים"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 8).take 3 = ["יוסי", "הגלילי", "דאמר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 10).take 4 = ["דאמר", "ממון", "בעלים", "הוא"]) ∧
    (ownersProperty true true = true ∧ ownersProperty false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 21).take 5 = ["לרבות", "קדשים", "קלים", "שהן", "ממונו"]) ∧
    (ownersProperty l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LesserOfferingsAreTheOwnersProperty
