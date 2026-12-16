import VerifiedTalmud.Catalog
/-! 47b:12. The objection cites two cases without the two hairs. The pair of release requirements represents partial effectiveness in the cited mishna. In the aligned account both a bill of divorce and halitza are required in each case. The resolution follows separately. -/
namespace Talmud.TheTwoAgesInTheYevamotChallenge
open Catalog

def words : List String := ["גמ׳", "ורמינהי", "אחד", "לי", "בן", "תשע", "שנים", "ויום", "אחד", "ואחד", "לי", "בן", "עשרים", "שלא", "הביא", "שתי", "שערות"]

abbrev release447 (older : Bool) := if older then ("twenty",true,true) else ("nine and one day",true,true)

theorem textualCase  :
    ((words.drop 1).take 16 = ["ורמינהי", "אחד", "לי", "בן", "תשע", "שנים", "ויום", "אחד", "ואחד", "לי", "בן", "עשרים", "שלא", "הביא", "שתי", "שערות"]) ∧
    ((release447 true).1 ≠ (release447 false).1 ∧ (release447 true).2 = (release447 false).2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 2).take 15 = ["אחד", "לי", "בן", "תשע", "שנים", "ויום", "אחד", "ואחד", "לי", "בן", "עשרים", "שלא", "הביא", "שתי", "שערות"]) ∧
    ((release447 a).2 = (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheTwoAgesInTheYevamotChallenge
