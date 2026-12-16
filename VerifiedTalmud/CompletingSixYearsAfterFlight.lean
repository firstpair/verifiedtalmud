import VerifiedTalmud.Catalog
/-! 16b:21. Count completed years of service toward the cited six. The model credits only service actually rendered. Compare the balance after actual service with a hypothetical balance crediting the absence as well. A positive absence matters while the term is incomplete. -/
namespace Talmud.CompletingSixYearsAfterFlight
open Catalog

def words : List String := ["בורח", "השלמה", "בעי", "דתניא", "מנין", "לבורח", "שחייב", "להשלים", "ת\"ל", "(שמות", "כא,", "ב)", "שש", "שנים", "יעבד"]

abbrev balance106 (served : Nat) := 6 - served

theorem textualCase (s : Nat) :
    ((words.drop 4).take 4 = ["מנין", "לבורח", "שחייב", "להשלים"] ∧
     (words.drop 12).take 3 = ["שש", "שנים", "יעבד"]) ∧
    (s ≤ 6 → s + balance106 s = 6) := by
  refine ⟨by decide, ?_⟩
  unfold balance106
  omega

theorem consequence (s a : Nat) :
    ((words.drop 0).take 3 = ["בורח", "השלמה", "בעי"] ∧
     (words.drop 12).take 3 = ["שש", "שנים", "יעבד"]) ∧
    (balance106 (s + a) < balance106 s ↔ s < 6 ∧ 0 < a) := by
  refine ⟨by decide, ?_⟩
  unfold balance106
  omega

end Talmud.CompletingSixYearsAfterFlight
