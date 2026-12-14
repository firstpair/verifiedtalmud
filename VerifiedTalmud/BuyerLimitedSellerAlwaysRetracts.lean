import VerifiedTalmud.Catalog
/-! 50b:10. The first flag records the seller; the second that the time to show a merchant or relative has not passed. Rav Naḥman says always. -/
namespace Talmud.BuyerLimitedSellerAlwaysRetracts
open Catalog

def words : List String := ["עד", "מתי", "מותר", "להחזיר", "כו':", "אמר", "רב", "נחמן", "לא", "שנו", "אלא", "לוקח", "אבל", "מוכר", "לעולם", "חוזר", "נימא", "מסייע", "ליה", "חזרו", "לדברי", "חכמים", "אי", "אמרת", "בשלמא", "מוכר", "לעולם", "חוזר"]

abbrev mayRetract (isSeller withinTime : Bool) := isSeller || withinTime

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 5 = ["אמר", "רב", "נחמן", "לא", "שנו"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 4 = ["לא", "שנו", "אלא", "לוקח"]) ∧
    (mayRetract false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 12).take 4 = ["אבל", "מוכר", "לעולם", "חוזר"]) ∧
    (mayRetract true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BuyerLimitedSellerAlwaysRetracts
