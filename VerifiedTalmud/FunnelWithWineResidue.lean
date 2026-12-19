import VerifiedTalmud.Catalog
/-! 72a:12–13. The flag says whether residue remains. Not a connection. -/
namespace Talmud.FunnelWithWineResidue
open Catalog

def paragraph12 : List String := ["מתני׳", "נטל", "את", "המשפך", "ומדד", "לתוך", "צלוחיתו", "של", "עובד", "כוכבים", "וחזר", "ומדד", "לתוך", "צלוחיתו", "של", "ישראל", "אם", "יש", "בו", "עכבת", "יין", "אסור", "המערה", "מכלי", "אל", "כלי", "את", "שעירה", "ממנו", "מותר", "ואת", "שעירה", "לתוכו", "אסור:"]
def paragraph13 : List String := ["גמ׳", "תנן", "התם", "הנצוק", "והקטפרס", "ומשקה", "טופח", "אינו", "חיבור", "לא", "לטומאה", "ולא", "לטהרה", "האשבורן", "חיבור", "לטומאה", "ולטהרה"]

def words : List String := paragraph12 ++ paragraph13
abbrev forbidden3691 (residue : Bool) : Bool := residue

theorem textualCase  :
    ((words.drop 16).take 6 = ["אם", "יש", "בו", "עכבת", "יין", "אסור"]) ∧
    (forbidden3691 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 6 = ["הנצוק", "והקטפרס", "ומשקה", "טופח", "אינו", "חיבור"]) ∧
    (forbidden3691 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FunnelWithWineResidue
