import VerifiedTalmud.Catalog
/-! 80a:1. Mountain is the higher risk. In the two reversals liability follows actual mountain use. Legumes are slippery. Of the two switches only departing from grain for legumes creates liability. -/
namespace Talmud.RiskOfChangedWork
open Catalog

def words : List String := ["מתני׳", "השוכר", "את", "הפרה", "לחרוש", "בהר", "וחרש", "בבקעה", "אם", "נשבר", "הקנקן", "פטור", "בבקעה", "וחרש", "בהר", "אם", "נשבר", "הקנקן", "חייב", "לדוש", "בקטנית", "ודש", "בתבואה", "פטור", "לדוש", "בתבואה", "ודש", "בקטנית", "חייב", "מפני", "שהקטנית", "מחלקת"]

abbrev liable517 (agreedRisk actualRisk : Bool) := !agreedRisk && actualRisk

theorem textualCase (m : Bool) :
    ((words.drop 4).take 8 = ["לחרוש", "בהר", "וחרש", "בבקעה", "אם", "נשבר", "הקנקן", "פטור"] ∧
     (words.drop 12).take 7 = ["בבקעה", "וחרש", "בהר", "אם", "נשבר", "הקנקן", "חייב"]) ∧
    (liable517 (!m) m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (l : Bool) :
    ((words.drop 19).take 5 = ["לדוש", "בקטנית", "ודש", "בתבואה", "פטור"] ∧
     (words.drop 24).take 8 = ["לדוש", "בתבואה", "ודש", "בקטנית", "חייב", "מפני", "שהקטנית", "מחלקת"]) ∧
    (liable517 l (!l) = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RiskOfChangedWork
