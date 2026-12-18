import VerifiedTalmud.Catalog
/-! 30a:9–10. Assume warning conveys knowledge and vary prior awareness and persistence. This models the stated reasoning for ineffective reproof. The rejected limitation would warn for a Torah rule. In the example of the additional fast time, assume continued conduct regardless of warning. -/
namespace Talmud.TheLimitOfIneffectiveReproof
open Catalog

def paragraph9 : List String := ["אלא", "הנח", "להם", "לישראל", "מוטב", "שיהיו", "שוגגין", "ואל", "יהיו", "מזידין", "הכא", "נמי", "הנח", "להם", "לישראל", "מוטב", "שיהיו", "שוגגין", "ואל", "יהיו", "מזידין"]
def paragraph10 : List String := ["והני", "מילי", "בדרבנן", "אבל", "בדאורייתא", "לא", "ולא", "היא", "לא", "שנא", "בדאורייתא", "ולא", "שנא", "בדרבנן", "לא", "אמרינן", "להו", "ולא", "מידי", "דהא", "תוספת", "יום", "הכפורים", "דאורייתא", "הוא", "ואכלי", "ושתו", "עד", "שחשכה", "ולא", "אמרינן", "להו", "ולא", "מידי:"]

def words : List String := paragraph9 ++ paragraph10
abbrev deliberate1952 (aware warned persists : Bool) := (aware || warned) && persists

theorem textualCase (a p : Bool) :
    ((words.drop 4).take 6 = ["מוטב", "שיהיו", "שוגגין", "ואל", "יהיו", "מזידין"]) ∧
    (deliberate1952 a true p ≠ deliberate1952 a false p ↔ a = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

theorem consequence (a t : Bool) :
    ((words.drop 29).take 6 = ["לא", "שנא", "בדאורייתא", "ולא", "שנא", "בדרבנן"] ∧
     (words.drop 40).take 6 = ["דהא", "תוספת", "יום", "הכפורים", "דאורייתא", "הוא"]) ∧
    (deliberate1952 a t true ≠ deliberate1952 a false true ↔ t = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

end Talmud.TheLimitOfIneffectiveReproof
