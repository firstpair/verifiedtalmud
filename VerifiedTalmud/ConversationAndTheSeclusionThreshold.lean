import VerifiedTalmud.Catalog
/-! 2a:2–3. Assume the stated warning and prior eligibility for teruma. Compare the two permissions in the order given. Hold all other circumstances of the comparison fixed. -/
namespace Talmud.ConversationAndTheSeclusionThreshold
open Catalog

def paragraph2 : List String := ["כיצד", "מקנא", "לה", "אומר", "לה", "בפני", "שנים", "אל", "תדברי", "עם", "איש", "פלוני", "ודברה", "עמו", "עדיין", "היא", "מותרת", "לביתה", "ומותרת", "לאכול", "בתרומה"]
def paragraph3 : List String := ["נכנסה", "עמו", "לבית", "הסתר", "ושהתה", "עמו", "כדי", "טומאה", "אסורה", "לביתה", "ואסורה", "לאכול", "בתרומה", "ואם", "מת", "חולצת", "ולא", "מתייבמת"]

def words : List String := paragraph2 ++ paragraph3
abbrev restriction (secluded duration : Bool) := secluded && duration
abbrev permissions (s d : Bool) := (!restriction s d, !restriction s d)

theorem textualCase (s d : Bool) :
    ((words.drop 12).take 9 = ["ודברה", "עמו", "עדיין", "היא", "מותרת", "לביתה", "ומותרת", "לאכול", "בתרומה"] ∧
     (words.drop 21).take 8 = ["נכנסה", "עמו", "לבית", "הסתר", "ושהתה", "עמו", "כדי", "טומאה"]) ∧
    (permissions s d ≠ permissions false d ↔ s = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (s : Bool) :
    ((words.drop 29).take 5 = ["אסורה", "לביתה", "ואסורה", "לאכול", "בתרומה"]) ∧
    (permissions s false ≠ permissions s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ConversationAndTheSeclusionThreshold
