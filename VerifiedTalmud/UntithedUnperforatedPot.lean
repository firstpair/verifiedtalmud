import VerifiedTalmud.Catalog
/-! 47b:8. The question assumes that eating produce untithed under Torah law cannot support participation in zimmun. The reply extends the exclusion to the rabbinic example. Model only the impediment from untithed produce. -/
namespace Talmud.UntithedUnperforatedPot
open Catalog

def words : List String := ["אכל", "טבל", "ומעשר", "וכו':", "טבל", "פשיטא", "לא", "צריכא", "בטבל", "טבול", "מדרבנן", "ה\"ד", "בעציץ", "שאינו", "נקוב:"]

inductive Obligation where
  | torah | rabbinic
  deriving DecidableEq
def barredFromZimmun (_ : Obligation) (untithed : Bool) := untithed

theorem textualCase  :
    ((words.drop 4).take 2 = ["טבל", "פשיטא"]) ∧
    (barredFromZimmun .torah true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (unpaid : Bool) :
    ((words.drop 8).take 3 = ["בטבל", "טבול", "מדרבנן"] ∧
     (words.drop 12).take 3 = ["בעציץ", "שאינו", "נקוב:"]) ∧
    (barredFromZimmun .torah unpaid = barredFromZimmun .rabbinic unpaid) := by
  refine ⟨by decide, ?_⟩
  cases unpaid <;> decide

end Talmud.UntithedUnperforatedPot
