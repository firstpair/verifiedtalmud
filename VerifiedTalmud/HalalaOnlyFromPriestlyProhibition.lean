import VerifiedTalmud.Catalog
/-! 77b:14–15. The pair records the statuses of zona and ḥalala. A relation punishable by karet makes her a zona. Abaye answers that only a priestly prohibition does, so the a fortiori argument is not accepted. -/
namespace Talmud.HalalaOnlyFromPriestlyProhibition
open Catalog

def paragraph14 : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "ישראל", "הבא", "על", "אחותו", "זונה", "משוי", "לה", "חללה", "משוי", "לה", "או", "לא", "משוי", "לה"]
def paragraph15 : List String := ["מי", "אמרינן", "קל", "וחומר", "מחייבי", "לאוין", "הויא", "חללה", "מחייבי", "כריתות", "לא", "כל", "שכן", "או", "דילמא", "אין", "חללה", "אלא", "מאיסור", "כהונה", "אמר", "ליה", "אין", "(איסור)", "חללה", "אלא", "מאיסור", "כהונה", "בלבד"]

def words : List String := paragraph14 ++ paragraph15
abbrev outcome (priestlyProhibition karet : Bool) : Bool × Bool := (karet || priestlyProhibition, priestlyProhibition)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 4).take 1 = ["לאביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 7 = ["ישראל", "הבא", "על", "אחותו", "זונה", "משוי", "לה"]) ∧
    ((outcome p true).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p k : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 43).take 5 = ["חללה", "אלא", "מאיסור", "כהונה", "בלבד"]) ∧
    ((outcome p k).2 = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases k <;> decide

end Talmud.HalalaOnlyFromPriestlyProhibition
