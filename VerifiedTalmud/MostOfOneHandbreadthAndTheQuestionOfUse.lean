import VerifiedTalmud.Catalog
/-! 124a:12. Use four quarter-handbreadths for the small oven of Rabbi Yannai’s school at 124a:9. Restrict the model to integral quarters. This is the reading under question before Abaye responds. Test the question by imposing that functional minimum as a hypothesis. It leaves only the whole oven and thus no proper remnant. -/
namespace Talmud.MostOfOneHandbreadthAndTheQuestionOfUse
open Catalog

def words : List String := ["אמר", "מר", "שיריו", "ברובו", "רובו", "דטפח", "למאי", "הוי"]

abbrev majority1566 (whole part : Nat) := part ≤ whole ∧ whole < 2 * part
def inPassage (p : Person) : Bool := [«rabbi-yannai»].contains p

theorem textualCase (p : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 2).take 6 = ["שיריו", "ברובו", "רובו", "דטפח", "למאי", "הוי"]) ∧
    ((majority1566 4 p ∧ p < 4) ↔ p = 3) := by
  refine ⟨by decide, ?_⟩
  unfold majority1566; omega

theorem consequence (p : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 4).take 4 = ["רובו", "דטפח", "למאי", "הוי"]) ∧
    ((majority1566 4 p ∧ 4 ≤ p) ↔ p = 4) := by
  refine ⟨by decide, ?_⟩
  unfold majority1566; omega

end Talmud.MostOfOneHandbreadthAndTheQuestionOfUse
