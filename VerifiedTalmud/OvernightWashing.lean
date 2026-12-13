import VerifiedTalmud.Catalog
/-! 19b:16. Separate the two changes of time. -/
namespace Talmud.OvernightWashing
open Catalog

def words : List String := ["ת\"ר", "קידש", "ידיו", "ורגליו", "ביום", "אין", "צריך", "לקדש", "בלילה", "בלילה", "צריך", "לקדש", "ביום", "דברי", "רבי", "שהיה", "רבי", "אומר", "לינה", "מועלת", "בקידוש", "ידים", "ורגלים", "רבי", "אלעזר", "ברבי", "שמעון", "אומר", "אין", "לינה", "מועלת", "בקידוש", "ידים", "ורגלים"]

def renew (p : Person) (nightFirst : Bool) := decide (p = «rabi») && nightFirst
theorem contrast : words.drop 29 = (words.drop 18).take 5 ∧ words[28]? = some "אין" ∧
    renew «rabi» true ≠ renew «rabbi-elazar-b-shimon» true := by decide
theorem boundary (b : Bool) : renew «rabi» b ≠ renew «rabbi-elazar-b-shimon» b ↔ b = true := by cases b <;> decide

end Talmud.OvernightWashing
