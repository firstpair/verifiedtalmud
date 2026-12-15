import VerifiedTalmud.Catalog
/-! 23a:22. True denotes eligibility. Compare the two candidates with no assumption that the exclusion is exhaustive. Test a hypothetical exhaustive reading only. Rabbi Ami’s response continues beyond this fragment. -/
namespace Talmud.TheOpeningInferenceOnReceivingAGet
open Catalog

def words : List String := ["בעו", "מיניה", "מרבי", "אמי", "עבד", "מהו", "שיעשה", "שליח", "לקבל", "גט", "אשה", "מיד", "בעלה", "אמר", "להו", "מדקא", "פסיל", "ליה", "לעובד", "כוכבים"]

abbrev compatible (gentile slave : Bool) (exhaustive : Bool) := gentile = false ∧ (exhaustive = true → slave = true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 2).take 2 = ["מרבי", "אמי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 4).take 9 = ["עבד", "מהו", "שיעשה", "שליח", "לקבל", "גט", "אשה", "מיד", "בעלה"] ∧
     (words.drop 15).take 5 = ["מדקא", "פסיל", "ליה", "לעובד", "כוכבים"]) ∧
    (compatible false s false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 15).take 5 = ["מדקא", "פסיל", "ליה", "לעובד", "כוכבים"]) ∧
    (compatible false s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheOpeningInferenceOnReceivingAGet
