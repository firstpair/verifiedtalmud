import VerifiedTalmud.Catalog
/-! 26a:5–6. The flag says whether a gentile was with them. One has a gentile with them, one not. -/
namespace Talmud.TaxCollectorsWhoEntered
open Catalog

def paragraph5 : List String := ["מתני׳", "הגבאין", "שנכנסו", "לתוך", "הבית", "וכן", "הגנבים", "שהחזירו", "את", "הכלים", "נאמנין", "לומר", "לא", "נגענו", "ובירושלים", "נאמנין", "על", "הקודש", "ובשעת", "הרגל", "אף", "על", "התרומה:"]
def paragraph6 : List String := ["גמ׳", "ורמינהי", "הגבאין", "שנכנסו", "לתוך", "הבית", "הבית", "כולו", "טמא", "ל\"ק", "הא", "דאיכא", "נכרי", "בהדייהו", "הא", "דליכא", "נכרי", "בהדייהו", "דתנן", "אם", "יש", "נכרי", "עמהן", "נאמנין", "לומר", "לא", "נכנסנו", "אבל", "אין", "נאמנים", "לומר", "נכנסנו", "אבל", "לא", "נגענו"]

def words : List String := paragraph5 ++ paragraph6
abbrev believed2625 (gentileWithThem : Bool) : Bool := !gentileWithThem

theorem textualCase  :
    ((words.drop 1).take 13 = ["הגבאין", "שנכנסו", "לתוך", "הבית", "וכן", "הגנבים", "שהחזירו", "את", "הכלים", "נאמנין", "לומר", "לא", "נגענו"]) ∧
    (believed2625 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 9 = ["ל\"ק", "הא", "דאיכא", "נכרי", "בהדייהו", "הא", "דליכא", "נכרי", "בהדייהו"]) ∧
    (believed2625 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TaxCollectorsWhoEntered
