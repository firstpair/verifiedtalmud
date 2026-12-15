import VerifiedTalmud.Catalog
/-! 33a:9–10. Use the chamber distinction in the suggested proof from Yohanan’s rule, with the lavatory excluded independently. Treat unavoidable thought as the proposed exception, without making it a deliberate choice. -/
namespace Talmud.InnerAndOuterChambersOfTheBathhouse
open Catalog

def paragraph9 : List String := ["לא", "קשיא", "הא", "בבתי", "גואי", "הא", "בבתי", "בראי"]
def paragraph10 : List String := ["ה\"נ", "מסתברא", "דאמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "בכל", "מקום", "מותר", "להרהר", "חוץ", "מבית", "המרחץ", "ומבית", "הכסא", "דילמא", "לאונסיה", "שאני"]

def words : List String := paragraph9 ++ paragraph10
abbrev deliberateStudy (inner lavatory : Bool) := !inner && !lavatory
abbrev compatibleThought (inner unavoidable : Bool) := deliberateStudy inner false || unavoidable

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 11).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["הא", "בבתי", "גואי", "הא", "בבתי", "בראי"] ∧
     (words.drop 18).take 9 = ["בכל", "מקום", "מותר", "להרהר", "חוץ", "מבית", "המרחץ", "ומבית", "הכסא"]) ∧
    (deliberateStudy i false = !i ∧ deliberateStudy i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 3 = ["דילמא", "לאונסיה", "שאני"]) ∧
    (compatibleThought true u = compatibleThought false u ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.InnerAndOuterChambersOfTheBathhouse
