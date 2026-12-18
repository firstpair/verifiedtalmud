import VerifiedTalmud.Catalog
/-! 95a:1–2. The flag says whether they wrote mutual authorization. Mutual authorization. -/
namespace Talmud.AuthorizationBetweenBuyers
open Catalog

def paragraph1 : List String := ["טירפא", "מאייר", "ואילך", "א\"ל", "יכלי", "למימר", "לך", "את", "בר", "חד", "בניסן", "את"]
def paragraph2 : List String := ["מאי", "תקנתיה", "נכתבו", "הרשאה", "להדדי:"]

def words : List String := paragraph1 ++ paragraph2
abbrev canCollect2320 (authorized : Bool) := authorized

theorem textualCase  :
    ((words.drop 4).take 8 = ["יכלי", "למימר", "לך", "את", "בר", "חד", "בניסן", "את"]) ∧
    (canCollect2320 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 3 = ["נכתבו", "הרשאה", "להדדי:"]) ∧
    (canCollect2320 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AuthorizationBetweenBuyers
