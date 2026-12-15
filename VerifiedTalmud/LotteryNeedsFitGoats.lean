import VerifiedTalmud.Catalog
/-! 6b:19. The lottery fixes roles only for animals fit for either role: the first flag marks an animal fit to be offered to the Lord, the second one fit to be sent away. A blemished goat fails the first, so the lottery cannot assign it. The first flag marks that the lottery requires fitness for both roles, the second that a blemished animal is fit to be offered. Since the lottery already requires both and a blemished animal is unfit, no verse is needed. -/
namespace Talmud.LotteryNeedsFitGoats
open Catalog

def words : List String := ["טעמא", "דכתב", "קרא", "לה'", "הוא", "דלא", "מייתי", "שעיר", "המשתלח", "הא", "לא", "רבי", "קרא", "לה'", "הוה", "אמינא", "שעיר", "המשתלח", "בעל", "מום", "שפיר", "דמי", "מכדי", "אין", "הגורל", "קבוע", "אלא", "בדבר", "הראוי"]

abbrev lotFits (fitForLord fitToSend : Bool) : Bool := fitForLord && fitToSend
abbrev needVerse (lotRequiresBoth blemishedFit : Bool) : Bool := !lotRequiresBoth || blemishedFit

theorem textualCase (s : Bool) :
    ((words.drop 23).take 6 = ["אין", "הגורל", "קבוע", "אלא", "בדבר", "הראוי"]) ∧
    (lotFits false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    ((words.drop 16).take 6 = ["שעיר", "המשתלח", "בעל", "מום", "שפיר", "דמי"]) ∧
    (needVerse true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.LotteryNeedsFitGoats
