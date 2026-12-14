import VerifiedTalmud.Catalog
/-! 29a:16–17. The Gemara calls this case obvious. All come on account of the fee, so the ninety-nine extra lambs are forbidden too. -/
namespace Talmud.HundredLambsForOneFee
open Catalog

def paragraph16 : List String := ["גמ׳", "אמר", "מר", "ואפילו", "הן", "מאה", "כולן", "אסורין", "היכי", "דמי", "אילימא", "דשקלה", "אגרא", "מאה", "בהמות", "פשיטא", "דכולהו", "אסירי", "מה", "לי", "חד", "מה", "לי", "מאה"]
def paragraph17 : List String := ["לא", "צריכא", "דשקלה", "אגרא", "חדא", "ויהיב", "לה", "מאה", "דכולהו", "מכח", "אתנן", "קאתי"]

def words : List String := paragraph16 ++ paragraph17
abbrev extra (agreedFee handed : Nat) : Nat := handed - agreedFee
abbrev forbidden (agreedFee handed : Nat) : Nat := agreedFee + extra agreedFee handed

theorem textualCase  :
    ((words.drop 11).take 7 = ["דשקלה", "אגרא", "מאה", "בהמות", "פשיטא", "דכולהו", "אסירי"]) ∧
    (forbidden 100 100 = 100 ∧ extra 100 100 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 6 = ["דשקלה", "אגרא", "חדא", "ויהיב", "לה", "מאה"]) ∧
    (extra 1 100 = 99 ∧ forbidden 1 100 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HundredLambsForOneFee
