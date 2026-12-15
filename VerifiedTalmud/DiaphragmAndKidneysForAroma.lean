import VerifiedTalmud.Catalog
/-! 79a:11–12. The first flag marks fat that remains, the second any other part burned for aroma, such as the diaphragm and kidneys. Whatever is burned for aroma allows the blood to be sprinkled. From fat alone one would exclude the diaphragm and kidneys; from aroma alone one might exclude fat; each word adds a case. -/
namespace Talmud.DiaphragmAndKidneysForAroma
open Catalog

def paragraph11 : List String := ["רבי", "יוחנן", "דידיה", "אמר", "אמר", "קרא", "לריח", "ניחוח", "כל", "שאתה", "מעלה", "לריח", "ניחוח"]
def paragraph12 : List String := ["ואיצטריך", "למכתב", "חלב", "ואיצטריך", "למכתב", "ריח", "ניחוח", "דאי", "כתב", "רחמנא", "חלב", "הוה", "אמינא", "חלב", "אין", "יותרת", "הכבד", "ושתי", "הכליות", "לא", "כתב", "רחמנא", "לריח", "ניחוח", "ואי", "כתב", "רחמנא", "לריח", "ניחוח", "הוה", "אמינא", "כל", "העולין", "לריח", "ניחוח", "ואפי'", "מנחה", "כתב", "רחמנא", "חלב:"]

def words : List String := paragraph11 ++ paragraph12
abbrev sprinkles (fatLeft aromaPart : Bool) : Bool := fatLeft || aromaPart

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 5 = ["כל", "שאתה", "מעלה", "לריח", "ניחוח"]) ∧
    (sprinkles f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 7 = ["ואיצטריך", "למכתב", "חלב", "ואיצטריך", "למכתב", "ריח", "ניחוח"]) ∧
    (sprinkles true a = true ∧ sprinkles false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DiaphragmAndKidneysForAroma
