import VerifiedTalmud.Catalog
/-! 22b:17–18. Only where the master benefits and the slave suffers; in intercourse both benefit, so she is not acquired. The first flag is that the master benefits; the second that the slave suffers. Rav Aḥai bar Adda of Aḥa: who says both do not benefit there too? He is not in the catalog and is left unnamed. The first flag is typical intercourse; the second the claim that both benefit. -/
namespace Talmud.AtypicalIntercourseAndAcquisition
open Catalog

def paragraph17 : List String := ["השתא", "דאמרת", "הגביהו", "הוא", "לרבו", "קנאו", "אלא", "מעתה", "שפחה", "כנענית", "תקנה", "בביאה", "כי", "קאמרינן", "זה", "נהנה", "וזה", "מצטער", "הכא", "זה", "נהנה", "וזה", "נהנה", "הוא"]
def paragraph18 : List String := ["שלא", "כדרכה", "מאי", "איכא", "למימר", "אמר", "רב", "אחיי", "[בר", "אדא]", "דמן", "אחא", "מאן", "לימא", "לן", "דלאו", "הנאה", "אית", "להו", "לתרוייהו", "ועוד", "משכבי", "אשה", "כתיב", "הקישה", "הכתוב", "כדרכה", "לשלא", "כדרכה"]

def words : List String := paragraph17 ++ paragraph18
abbrev acquiresByService (masterBenefits slaveSuffers : Bool) : Bool := masterBenefits && slaveSuffers
abbrev bothBenefit (typical : Bool) (claimed : Bool) : Bool := typical || claimed

theorem textualCase (m : Bool) :
    ((words.drop 12).take 6 = ["כי", "קאמרינן", "זה", "נהנה", "וזה", "מצטער"]) ∧
    (acquiresByService true true = true ∧ acquiresByService m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c : Bool) :
    ((words.drop 36).take 8 = ["מאן", "לימא", "לן", "דלאו", "הנאה", "אית", "להו", "לתרוייהו"]) ∧
    (bothBenefit false true = true ∧ bothBenefit true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AtypicalIntercourseAndAcquisition
