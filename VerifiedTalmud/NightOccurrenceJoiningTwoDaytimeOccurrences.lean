import VerifiedTalmud.Catalog
/-! 8a:14. The two daytime occurrences alone fall short. The cited teaching joins the one at night to them. Compare the rejected omission with the combined count solely for the three-occurrence threshold. No independent nighttime liability is inferred. -/
namespace Talmud.NightOccurrenceJoiningTwoDaytimeOccurrences
open Catalog

def words : List String := ["לדברי", "האומר", "פשיטא", "ראה", "אחת", "בלילה", "וב'", "ביום", "איצטריכא", "ליה", "מהו", "דתימא", "כיון", "דלאו", "בזמן", "חיובא", "קחזי", "ליה", "לא", "תצטרף", "קמ\"ל:"]

abbrev threshold146 (night day : Nat) := 3 ≤ night + day

theorem textualCase  :
    ((words.drop 3).take 7 = ["ראה", "אחת", "בלילה", "וב'", "ביום", "איצטריכא", "ליה"]) ∧
    (¬ threshold146 0 2 ∧ threshold146 1 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    ((words.drop 12).take 9 = ["כיון", "דלאו", "בזמן", "חיובא", "קחזי", "ליה", "לא", "תצטרף", "קמ\"ל:"]) ∧
    ((threshold146 1 d ∧ ¬ threshold146 0 d) ↔ d = 2) := by
  refine ⟨by decide, ?_⟩
  unfold threshold146; omega

end Talmud.NightOccurrenceJoiningTwoDaytimeOccurrences
