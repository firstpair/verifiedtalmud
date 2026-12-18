import VerifiedTalmud.Catalog
/-! 117a:20. The Sages describe a recurring institution by the prophets. Keep an independently appropriate occasion separate from a recitation for deliverance from trouble. Test the timing of Hallel for redemption. This model leaves other prayers during danger open. -/
namespace Talmud.HallelWhenDeliveranceComes
open Catalog

def words : List String := ["וחכמים", "אומרים", "נביאים", "שביניהן", "תיקנו", "להם", "לישראל", "שיהו", "אומרים", "אותו", "על", "כל", "פרק", "ופרק", "ועל", "כל", "צרה", "וצרה", "שלא", "תבא", "עליהם", "לישראל", "ולכשנגאלין", "אומרים", "אותו", "על", "גאולתן:"]

abbrev recite1701 (occasion trouble delivered : Bool) := occasion || (trouble && delivered)

theorem textualCase (o t : Bool) :
    ((words.drop 10).take 4 = ["על", "כל", "פרק", "ופרק"] ∧
     (words.drop 22).take 5 = ["ולכשנגאלין", "אומרים", "אותו", "על", "גאולתן:"]) ∧
    (recite1701 o t true ≠ recite1701 o t false ↔ o = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases t <;> decide

theorem consequence (o t d : Bool) :
    ((words.drop 14).take 4 = ["ועל", "כל", "צרה", "וצרה"] ∧
     (words.drop 22).take 5 = ["ולכשנגאלין", "אומרים", "אותו", "על", "גאולתן:"]) ∧
    ((o || t) ≠ recite1701 o t d ↔ o = false ∧ t = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases t <;> cases d <;> decide

end Talmud.HallelWhenDeliveranceComes
