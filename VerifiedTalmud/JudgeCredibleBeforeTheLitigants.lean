import VerifiedTalmud.Catalog
/-! 74a:2–3. The first flag says the litigants still stand before him, the second that their writs were torn. He is believed only while they stand before him. The first flag says the writs were torn, the second that the case was decided at the judges’ discretion. A discretionary ruling may not come out the same, so it cannot be retried. -/
namespace Talmud.JudgeCredibleBeforeTheLitigants
open Catalog

def paragraph2 : List String := ["נאמן", "דיין", "לומר", "לזה", "זכיתי", "ולזה", "חייבתי", "במה", "דברים", "אמורים", "שבעלי", "דינים", "עומדים", "לפניו", "אבל", "אין", "בעלי", "דינים", "עומדים", "לפניו", "אינו", "נאמן", "וניחזי", "זכותא", "מאן", "נקיט"]
def paragraph3 : List String := ["לא", "צריכא", "דקריע", "זכותייהו", "וניהדר", "ונידיינינהו", "בשודא", "דדייני"]

def words : List String := paragraph2 ++ paragraph3
abbrev judgeCredible (litigantsPresent writsTorn : Bool) : Bool := litigantsPresent
abbrev canRejudge (writsTorn discretionary : Bool) : Bool := !discretionary

theorem textualCase (w : Bool) :
    ((words.drop 7).take 7 = ["במה", "דברים", "אמורים", "שבעלי", "דינים", "עומדים", "לפניו"]) ∧
    (judgeCredible true w = true ∧ judgeCredible false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (t : Bool) :
    ((words.drop 32).take 2 = ["בשודא", "דדייני"]) ∧
    (canRejudge t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.JudgeCredibleBeforeTheLitigants
