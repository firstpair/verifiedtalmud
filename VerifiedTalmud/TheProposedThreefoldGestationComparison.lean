import VerifiedTalmud.Catalog
/-! 8a:17. Apply the reported ratio twice, first to reach three and then nine years. This is the arithmetic of a challenge, without endorsing its natural history. Keep both ratios fixed and solve for the original unit. -/
namespace Talmud.TheProposedThreefoldGestationComparison
open Catalog

def words : List String := ["אימא", "כשם", "שנתקללה", "חיה", "מבהמה", "אחת", "לשלש", "שנים", "ומאי", "ניהו", "ארי", "מחמור", "כך", "נתקלל", "הוא", "מחיה", "אחת", "לשלש", "שנים", "דהוה", "ליה", "תשע", "שנים"]

abbrev triple77 (base : Nat) := 3 * base

theorem textualCase  :
    ((words.drop 0).take 8 = ["אימא", "כשם", "שנתקללה", "חיה", "מבהמה", "אחת", "לשלש", "שנים"] ∧
     (words.drop 10).take 2 = ["ארי", "מחמור"] ∧
     (words.drop 19).take 4 = ["דהוה", "ליה", "תשע", "שנים"]) ∧
    (triple77 1 = 3 ∧ triple77 (triple77 1) = 9) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 12).take 11 = ["כך", "נתקלל", "הוא", "מחיה", "אחת", "לשלש", "שנים", "דהוה", "ליה", "תשע", "שנים"]) ∧
    (triple77 (triple77 n) = 9 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold triple77
  omega

end Talmud.TheProposedThreefoldGestationComparison
