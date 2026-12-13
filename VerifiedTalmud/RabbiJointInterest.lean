import VerifiedTalmud.Catalog
/-! 52b:15–16. Assume joint ownership. Compare only whether one owner’s annulment carries over to the other share. With annulment of the first share given, the failure of extension distinguishes the later teaching. -/
namespace Talmud.RabbiJointInterest
open Catalog

def paragraph15 : List String := ["גמ׳", "מתני", "ליה", "ר'", "לר\"ש", "ברבי", "עובד", "כוכבים", "מבטל", "עבודת", "כוכבים", "שלו", "ושל", "חבירו", "א\"ל", "רבי", "שנית", "לנו", "בילדותך", "עובד", "כוכבים", "מבטל", "עבודת", "כוכבים", "שלו", "ושל", "ישראל", "דישראל", "מי", "קא", "מבטלה", "והא", "(דברים", "כז,", "טו)", "ושם", "בסתר", "כתיב", "א\"ר", "הילל", "בריה", "דרבי", "וולס", "לא", "נצרכה", "שיש", "לו", "בה", "שותפות"]
def paragraph16 : List String := ["בילדותו", "מאי", "קסבר", "ובזקנותו", "מאי", "קסבר", "בילדותו", "סבר", "ישראל", "אדעתא", "דעובד", "כוכבים", "פלח", "כיון", "דעובד", "כוכבים", "מבטל", "דנפשיה", "דישראל", "נמי", "מבטלה", "ובזקנותו", "סבר", "ישראל", "אדעתא", "דנפשיה", "פלח", "כי", "מבטל", "עובד", "כוכבים", "דנפשיה", "דישראל", "לא", "בטיל"]

def words : List String := paragraph15 ++ paragraph16
abbrev follows (earlier revoked : Bool) := earlier = true ∧ revoked = true

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 15).take 1 = ["רבי"]) else
  false

theorem textualCase (revoked : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 55).take 2 = ["בילדותו", "סבר"] ∧
     (words.drop 67).take 3 = ["דישראל", "נמי", "מבטלה"] ∧
     (words.drop 81).take 3 = ["דישראל", "לא", "בטיל"]) ∧
    ((follows true revoked ↔ follows false revoked) ↔ revoked = false) := by
  refine ⟨by decide, ?_⟩
  cases revoked <;> decide

theorem consequence (earlier : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 70).take 2 = ["ובזקנותו", "סבר"] ∧
     (words.drop 76).take 5 = ["כי", "מבטל", "עובד", "כוכבים", "דנפשיה"]) ∧
    (¬ follows earlier true ↔ earlier = false) := by
  refine ⟨by decide, ?_⟩
  cases earlier <;> decide

end Talmud.RabbiJointInterest
