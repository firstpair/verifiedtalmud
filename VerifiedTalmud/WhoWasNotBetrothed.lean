import VerifiedTalmud.Catalog
/-! 38b:1–2. The flag says whether her body changed. Betrothal leaves her body unchanged. -/
namespace Talmud.WhoWasNotBetrothed
open Catalog

def paragraph1 : List String := ["אימא", "בתולה", "לגזירה", "שוה", "ואשר", "לא", "אורסה", "פרט", "לנערה", "שנתארסה", "ונתגרשה"]
def paragraph2 : List String := ["מסתברא", "אשר", "לא", "אורסה", "לגזירה", "שוה", "שהרי", "אני", "קורא", "בה", "נערה", "בתולה", "אדרבה", "בתולה", "לגזירה", "שוה", "שהרי", "אני", "קורא", "בה", "אשר", "לא", "אורסה", "מסתברא", "הא", "אישתני", "גופה", "והא", "לא", "אישתני", "גופה"]

def words : List String := paragraph1 ++ paragraph2
abbrev analogy2674 (bodyChanged : Bool) : Bool := !bodyChanged

theorem textualCase  :
    ((words.drop 0).take 4 = ["אימא", "בתולה", "לגזירה", "שוה"]) ∧
    (analogy2674 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 8 = ["מסתברא", "הא", "אישתני", "גופה", "והא", "לא", "אישתני", "גופה"]) ∧
    (analogy2674 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoWasNotBetrothed
