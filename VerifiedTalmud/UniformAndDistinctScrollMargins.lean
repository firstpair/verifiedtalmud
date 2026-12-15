import VerifiedTalmud.Catalog
/-! 14a:2. Interpret the objection as contrasting exact specifications at the two ends, not minimum allowances for excess material. For distinct pole and scroll measures either uniform reading fails one of the requirements. -/
namespace Talmud.UniformAndDistinctScrollMargins
open Catalog

def words : List String := ["ורמינהי", "תחלת", "ספר", "וסופו", "כדי", "לגול", "כדי", "לגול", "מאי", "אי", "כדי", "לגול", "עמוד", "קשיא", "הקף", "אי", "כדי", "לגול", "הקף", "קשיא", "עמוד"]

abbrev uniform73 (pole circumference margin : Nat) := margin = pole ∧ margin = circumference

theorem textualCase (p c m : Nat) :
    ((words.drop 1).take 5 = ["תחלת", "ספר", "וסופו", "כדי", "לגול"] ∧
     (words.drop 9).take 6 = ["אי", "כדי", "לגול", "עמוד", "קשיא", "הקף"]) ∧
    (uniform73 p c m ↔ p = c ∧ m = p) := by
  refine ⟨by decide, ?_⟩
  unfold uniform73
  omega

theorem consequence (p c : Nat) :
    ((words.drop 9).take 12 = ["אי", "כדי", "לגול", "עמוד", "קשיא", "הקף", "אי", "כדי", "לגול", "הקף", "קשיא", "עמוד"]) ∧
    (p ≠ c → ¬ uniform73 p c p ∧ ¬ uniform73 p c c) := by
  refine ⟨by decide, ?_⟩
  unfold uniform73
  omega

end Talmud.UniformAndDistinctScrollMargins
