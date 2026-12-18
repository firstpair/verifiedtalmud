import VerifiedTalmud.Catalog
/-! 88b:13–14. The flag says whether there is a valid explanation. When there is an explanation. -/
namespace Talmud.RumorWithExplanation
open Catalog

def paragraph13 : List String := ["מתני׳", "יצא", "שמה", "בעיר", "מקודשת", "הרי", "זו", "מקודשת", "מגורשת", "הרי", "זו", "מגורשת", "ובלבד", "שלא", "יהא", "שם", "אמתלא"]
def paragraph14 : List String := ["איזו", "היא", "אמתלא", "גירש", "איש", "פלוני", "את", "אשתו", "על", "תנאי", "זרק", "לה", "קידושיה", "ספק", "קרוב", "לה", "ספק", "קרוב", "לו", "זו", "היא", "אמתלא:"]

def words : List String := paragraph13 ++ paragraph14
abbrev rumorHolds2316 (explanation : Bool) := !explanation

theorem textualCase  :
    ((words.drop 1).take 7 = ["יצא", "שמה", "בעיר", "מקודשת", "הרי", "זו", "מקודשת"]) ∧
    (rumorHolds2316 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["ובלבד", "שלא", "יהא", "שם", "אמתלא"]) ∧
    (rumorHolds2316 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RumorWithExplanation
