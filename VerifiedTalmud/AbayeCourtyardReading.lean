import VerifiedTalmud.Catalog
/-! 20b:15–16. Under Abaye’s proposal the later clause concerns another courtyard. Compare with a reading that applies it to both. Model the proposed wording as requiring an explicit qualification when a different courtyard is intended. -/
namespace Talmud.AbayeCourtyardReading
open Catalog

def paragraph15 : List String := ["מתני׳", "חנות", "שבחצר", "יכול", "למחות", "בידו", "ולומר", "לו", "איני", "יכול", "לישן", "מקול", "הנכנסין", "ומקול", "היוצאין", "אבל", "עושה", "כלים", "יוצא", "ומוכר", "בתוך", "השוק", "ואינו", "יכול", "למחות", "בידו", "ולומר", "לו", "איני", "יכול", "לישן", "לא", "מקול", "הפטיש", "ולא", "מקול", "הריחים", "ולא", "מקול", "התינוקות:"]
def paragraph16 : List String := ["גמ׳", "מ\"ש", "רישא", "ומ\"ש", "סיפא", "אמר", "אביי", "סיפא", "אתאן", "לחצר", "אחרת", "א\"ל", "רבא", "אי", "הכי", "ליתני", "חצר", "אחרת", "מותר", "אלא", "אמר", "רבא"]

def words : List String := paragraph15 ++ paragraph16
abbrev coversLaterClause (otherCourtyard : Bool) := otherCourtyard

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 46).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 52).take 1 = ["רבא"]) else
  false

theorem textualCase (other : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 45).take 6 = ["אמר", "אביי", "סיפא", "אתאן", "לחצר", "אחרת"]) ∧
    (coversLaterClause other ≠ true ↔ other = false) := by
  refine ⟨by decide, ?_⟩
  cases other <;> decide

theorem consequence (other explicit : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 51).take 8 = ["א\"ל", "רבא", "אי", "הכי", "ליתני", "חצר", "אחרת", "מותר"]) ∧
    ((coversLaterClause other = true → explicit = true) ↔ other = false ∨ explicit = true) := by
  refine ⟨by decide, ?_⟩
  cases other <;> cases explicit <;> decide

end Talmud.AbayeCourtyardReading
