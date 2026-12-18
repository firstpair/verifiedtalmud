import VerifiedTalmud.Catalog
/-! 30a:15. Represent the contrast with an uncertain response by a clarity flag. A prompt but uncertain answer falls short of the combined standard. Use nonnegative delays in a common unit. Read sharpness as clarity and immediacy as zero delay in this idealized teaching. -/
namespace Talmud.AnAnswerReadyAtOnce
open Catalog

def words : List String := ["תנו", "רבנן", "ושננתם", "שיהו", "דברי", "תורה", "מחודדים", "בפיך", "שאם", "ישאל", "לך", "אדם", "דבר", "אל", "תגמגם", "ותאמר", "לו", "אלא", "אמור", "לו", "מיד", "שנאמר"]

abbrev ready1671 (clear : Bool) (delay : Nat) := clear = true ∧ delay = 0

theorem textualCase  :
    ((words.drop 13).take 8 = ["אל", "תגמגם", "ותאמר", "לו", "אלא", "אמור", "לו", "מיד"]) ∧
    (¬ready1671 false 0 ∧ ready1671 true 0) := by
  refine ⟨by decide, ?_⟩
  simp [ready1671]

theorem consequence (c d : Bool) (a b : Nat) :
    ((words.drop 2).take 6 = ["ושננתם", "שיהו", "דברי", "תורה", "מחודדים", "בפיך"] ∧
     (words.drop 18).take 3 = ["אמור", "לו", "מיד"]) ∧
    ((ready1671 c a ∧ ready1671 d b) ↔ ready1671 (c && d) (a+b)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> simp [ready1671]

end Talmud.AnAnswerReadyAtOnce
