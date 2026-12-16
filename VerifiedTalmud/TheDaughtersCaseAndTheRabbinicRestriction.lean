import VerifiedTalmud.Catalog
/-! 97a:10. At the Torah level the daughter prohibition discussed here follows marriage to the mother. The first case is assault without marriage. The second report invokes a separate rabbinic decree for the alleged relationship. The flag concerns this decree alone. -/
namespace Talmud.TheDaughtersCaseAndTheRabbinicRestriction
open Catalog

def words : List String := ["גמ׳", "תנינא", "להא", "דת\"ר", "אנס", "אשה", "מותר", "לישא", "בתה", "נשא", "אשה", "אסור", "לישא", "בתה", "ורמינהו", "הנטען", "מן", "האשה", "אסור", "באמה", "ובבתה", "ובאחותה", "מדרבנן"]

abbrev prohibited491 (married decree : Bool) := married || decree

theorem textualCase (m : Bool) :
    ((words.drop 4).take 10 = ["אנס", "אשה", "מותר", "לישא", "בתה", "נשא", "אשה", "אסור", "לישא", "בתה"]) ∧
    (prohibited491 m false = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    ((words.drop 15).take 8 = ["הנטען", "מן", "האשה", "אסור", "באמה", "ובבתה", "ובאחותה", "מדרבנן"]) ∧
    (prohibited491 false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheDaughtersCaseAndTheRabbinicRestriction
