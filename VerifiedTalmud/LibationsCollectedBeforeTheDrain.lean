import VerifiedTalmud.Catalog
/-! 11b:15. The first flag marks that they descended to the drainpipes, the second that some were collected above. Collected before reaching the bottom, they are still subject to misuse. Before descending they are always subject to misuse. -/
namespace Talmud.LibationsCollectedBeforeTheDrain
open Catalog

def words : List String := ["אפילו", "תימא", "ר'", "אלעזר", "בר", "רבי", "צדוק", "דאי", "קלט"]

abbrev misuse (descended collectedAbove : Bool) : Bool := !descended || collectedAbove

theorem textualCase (c : Bool) :
    ((words.drop 7).take 2 = ["דאי", "קלט"]) ∧
    (misuse true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 0).take 2 = ["אפילו", "תימא"]) ∧
    (misuse false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LibationsCollectedBeforeTheDrain
