import VerifiedTalmud.Catalog
/-! 5b:4. The school of Eliyahu teaches the analogy. Model its wording only. True denotes ox for the animal and yoke for the role. Swap the animal and compare tasks. The donkey is paired with carrying a load. -/
namespace Talmud.TheTwoImagesOfStudy
open Catalog

def words : List String := ["משלחי", "רגל", "השור", "והחמור", "תנא", "דבי", "אליהו", "לעולם", "ישים", "אדם", "עצמו", "על", "דברי", "תורה", "כשור", "לעול", "וכחמור", "למשאוי:"]

abbrev matches1984 (ox yoke : Bool) := ox == yoke

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 6).take 1 = ["אליהו"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 4).take 12 = ["תנא", "דבי", "אליהו", "לעולם", "ישים", "אדם", "עצמו", "על", "דברי", "תורה", "כשור", "לעול"]) ∧
    ((matches1984 true a && matches1984 false b) = true ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (x a b : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 14).take 4 = ["כשור", "לעול", "וכחמור", "למשאוי:"]) ∧
    (matches1984 x a = matches1984 (!x) b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases a <;> cases b <;> decide

end Talmud.TheTwoImagesOfStudy
