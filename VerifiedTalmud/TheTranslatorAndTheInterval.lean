import VerifiedTalmud.Catalog
/-! 69b:19. Use a common clock. Assume finishing just as the translator finishes creates no interruption. Model the challenge as stated. Take the final objection literally, without assuming the outcome of the later discussion. -/
namespace Talmud.TheTranslatorAndTheInterval
open Catalog

def words : List String := ["והא", "עלה", "קתני", "מדלגין", "בנביא", "ואין", "מדלגין", "בתורה", "ועד", "כמה", "מדלג", "בכדי", "שלא", "יפסיק", "התורגמן", "הא", "בתורה", "כלל", "כלל", "לא"]

abbrev allowed (prophets : Bool) (duration available : Nat) := prophets = true ∧ duration ≤ available

theorem textualCase (d k a : Nat) :
    ((words.drop 3).take 5 = ["מדלגין", "בנביא", "ואין", "מדלגין", "בתורה"] ∧
     (words.drop 11).take 4 = ["בכדי", "שלא", "יפסיק", "התורגמן"]) ∧
    (d ≤ a → (allowed true (d+k) a ↔ k ≤ a-d)) := by
  refine ⟨by decide, ?_⟩
  intro h; simp only [allowed, true_and]; omega

theorem consequence (a : Nat) :
    ((words.drop 15).take 5 = ["הא", "בתורה", "כלל", "כלל", "לא"]) ∧
    (allowed true 0 a ∧ ¬ allowed false 0 a) := by
  refine ⟨by decide, ?_⟩
  simp [allowed]

end Talmud.TheTranslatorAndTheInterval
