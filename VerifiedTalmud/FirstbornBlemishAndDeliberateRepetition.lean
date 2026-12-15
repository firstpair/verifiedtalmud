import VerifiedTalmud.Catalog
/-! 35a:2–3. Hold a qualifying blemish fixed. Intent means acting to secure the permitted status, distinct from merely performing an act. Compare play with deliberate pursuit of permission while varying the presence of the requisite blemish. -/
namespace Talmud.FirstbornBlemishAndDeliberateRepetition
open Catalog

def paragraph2 : List String := ["מתני׳", "מעשה", "בזכר", "של", "רחלים", "זקן", "ושערו", "מדולדל", "וראהו", "קסטור", "אחד", "ואמר", "מה", "טיבו", "של", "זה", "אמרו", "לו", "בכור", "הוא", "ואינו", "נשחט", "אלא", "א\"כ", "היה", "בו", "מום", "נטל", "פיגום", "וצרם", "אזנו", "ובא", "מעשה", "לפני", "חכמים", "והתירו", "ואחר", "שהתירו", "הלך", "וצירם", "באזני", "בכורות", "אחרים", "ואסרו"]
def paragraph3 : List String := ["פעם", "אחת", "היו", "תינוקות", "משחקין", "בשדה", "וקשרו", "זנבי", "טלאים", "זה", "בזה", "ונפסקה", "זנבו", "של", "אחד", "מהם", "והרי", "הוא", "בכור", "ובא", "מעשה", "לפני", "חכמים", "והתירו", "ראו", "שהתירו", "הלכו", "וקשרו", "זנבות", "בכורות", "אחרים", "ואסרו", "זה", "הכלל", "כל", "שהוא", "לדעתו", "אסור", "שלא", "לדעתו", "מותר:"]

def words : List String := paragraph2 ++ paragraph3
abbrev released (blemish forPermission : Bool) := blemish && !forPermission

theorem textualCase (p : Bool) :
    ((words.drop 31).take 5 = ["ובא", "מעשה", "לפני", "חכמים", "והתירו"] ∧
     (words.drop 36).take 8 = ["ואחר", "שהתירו", "הלך", "וצירם", "באזני", "בכורות", "אחרים", "ואסרו"]) ∧
    (released true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (b : Bool) :
    ((words.drop 68).take 8 = ["ראו", "שהתירו", "הלכו", "וקשרו", "זנבות", "בכורות", "אחרים", "ואסרו"] ∧
     (words.drop 78).take 7 = ["כל", "שהוא", "לדעתו", "אסור", "שלא", "לדעתו", "מותר:"]) ∧
    (released b false ≠ released b true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FirstbornBlemishAndDeliberateRepetition
