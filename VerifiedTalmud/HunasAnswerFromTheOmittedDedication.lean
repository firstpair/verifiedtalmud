import VerifiedTalmud.Catalog
/-! 32a:2–6. For the attempted changes in this baraita, maintenance property and priestly dedications both lack an effective reassignment. Group those origins together. Huna answers that the omitted origin has mixed outcomes. Only the value dedication to maintenance takes effect in his reading. -/
namespace Talmud.HunasAnswerFromTheOmittedDedication
open Catalog

def paragraph2 : List String := ["גמ׳", "אמר", "רב", "הונא", "קדשי", "מזבח", "שהתפיסן", "לחרמי", "כהנים", "לא", "עשה", "כלום", "מאי", "טעמא", "אמר", "קרא", "(ויקרא", "כז,", "כח)", "כל", "חרם", "קדש", "קדשים", "הוא", "לה'", "כל", "חרם", "דקדש", "קדשים", "הוי", "ההוא", "לה'", "ליהוי"]
def paragraph3 : List String := ["מיתיבי", "קדשי", "בדק", "הבית", "שהתפיסן", "בין", "לקדשי", "מזבח", "בין", "לחרמי", "כהנים", "לא", "עשה", "כלום"]
def paragraph4 : List String := ["חרמי", "כהנים", "שהתפיסן", "בין", "לקדשי", "מזבח", "בין", "לקדשי", "בדק", "הבית", "לא", "עשה", "כלום"]
def paragraph5 : List String := ["הא", "קדשי", "מזבח", "שהתפיס", "לחרמי", "כהנים", "מה", "שעשה", "עשוי", "תיובתא", "דרב", "הונא"]
def paragraph6 : List String := ["אמר", "לך", "רב", "הונא", "כי", "שיירה", "אהדא", "שיירה", "דקדשי", "מזבח", "שהתפיסן", "לבדק", "הבית", "מה", "שעשה", "עשוי", "אבל", "לחרמי", "כהנים", "לא", "עשה", "כלום"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev effective127 (altarOrigin maintenanceTarget : Bool) := altarOrigin && maintenanceTarget

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 1).take 11 = ["אמר", "רב", "הונא", "קדשי", "מזבח", "שהתפיסן", "לחרמי", "כהנים", "לא", "עשה", "כלום"] ∧
     (words.drop 33).take 4 = ["מיתיבי", "קדשי", "בדק", "הבית"] ∧
     (words.drop 47).take 3 = ["חרמי", "כהנים", "שהתפיסן"]) ∧
    (effective127 false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 60).take 9 = ["הא", "קדשי", "מזבח", "שהתפיס", "לחרמי", "כהנים", "מה", "שעשה", "עשוי"] ∧
     (words.drop 72).take 4 = ["אמר", "לך", "רב", "הונא"] ∧
     (words.drop 83).take 11 = ["לבדק", "הבית", "מה", "שעשה", "עשוי", "אבל", "לחרמי", "כהנים", "לא", "עשה", "כלום"]) ∧
    (effective127 true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.HunasAnswerFromTheOmittedDedication
