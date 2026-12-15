import VerifiedTalmud.Catalog
import VerifiedTalmud.UnsignedBillHandedBeforeWitnesses
/-! 86b:10–11. Fix the husband’s handwriting. Count signatures and test only the three listed grounds of uncertainty. The objection concerns inferring a certain divorce from allowing the second marriage to stand. Compare the missing date with an otherwise regular document. -/
namespace Talmud.UncertainBillsAndTheRivalWife
open Catalog

def paragraph10 : List String := ["ספק", "גירושין", "כתב", "בכתב", "ידו", "ואין", "עליו", "עדים", "יש", "עליו", "עדים", "ואין", "בו", "זמן", "יש", "בו", "זמן", "ואין", "בו", "אלא", "עד", "אחד", "הרי", "זה", "ספק", "גירושין"]
def paragraph11 : List String := ["ואי", "אמרת", "לא", "תצא", "צרתה", "אתיא", "ליבומי"]

def words : List String := paragraph10 ++ paragraph11
abbrev doubtful (handwritten dated : Bool) (witnesses : Nat) := (handwritten && witnesses == 0) || (!dated && decide (2 ≤ witnesses)) || (dated && witnesses == 1)

abbrev parallelWords := (words.drop 2).take 21

theorem textualCase (n : Nat) :
    ((words.drop 2).take 20 = ["כתב", "בכתב", "ידו", "ואין", "עליו", "עדים", "יש", "עליו", "עדים", "ואין", "בו", "זמן", "יש", "בו", "זמן", "ואין", "בו", "אלא", "עד", "אחד"] ∧
     parallelWords = ((Talmud.UnsignedBillHandedBeforeWitnesses.paragraph3).drop 13).take 21) ∧
    (doubtful true true n = true ↔ n ≤ 1) := by
  refine ⟨by decide, ?_⟩
  simp [doubtful]; omega

theorem consequence  :
    ((words.drop 22).take 4 = ["הרי", "זה", "ספק", "גירושין"] ∧
     (words.drop 26).take 7 = ["ואי", "אמרת", "לא", "תצא", "צרתה", "אתיא", "ליבומי"]) ∧
    (doubtful false false 2 = true ∧ doubtful false true 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UncertainBillsAndTheRivalWife
