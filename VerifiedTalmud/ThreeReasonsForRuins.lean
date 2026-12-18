import VerifiedTalmud.Catalog
/-! 3a:15. The flags give the three reasons. Suspicion forbids even a sound ruin. -/
namespace Talmud.ThreeReasonsForRuins
open Catalog

def words : List String := ["תנו", "רבנן", "מפני", "שלשה", "דברים", "אין", "נכנסין", "לחורבה", "מפני", "חשד", "מפני", "המפולת", "ומפני", "המזיקין.", "מפני", "חשד", "ותיפוק", "ליה", "משום", "מפולת"]

abbrev forbidden2307 (suspicion collapse demons : Bool) := suspicion || collapse || demons

theorem textualCase (s c d : Bool) :
    ((words.drop 8).take 6 = ["מפני", "חשד", "מפני", "המפולת", "ומפני", "המזיקין."]) ∧
    (forbidden2307 s c d = (s || c || d)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> cases d <;> decide

theorem consequence  :
    ((words.drop 16).take 4 = ["ותיפוק", "ליה", "משום", "מפולת"]) ∧
    (forbidden2307 true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeReasonsForRuins
