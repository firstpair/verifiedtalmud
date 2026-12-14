import VerifiedTalmud.Catalog
/-! 4a:11–12. The first flag marks that the item was impure, the second that it is still a usable vessel when found. Impurity is judged as at the time of finding, and a rusted or broken needle is not a vessel, so it is pure. The flags are as above, the second now marking that the carcass can still impart impurity. Found burned, it cannot, and the olives are pure; the Gemara uses both to ask why the needle is not presumed to have rusted only now. -/
namespace Talmud.RustedNeedleAndBurnedCreature
open Catalog

def paragraph11 : List String := ["והתנן", "מחט", "שנמצאת", "מלאה", "חלודה", "או", "שבורה", "טהורה", "שכל", "הטמאות", "כשעת", "מציאתן", "ואמאי", "לימא", "האי", "מעיקרא", "מחט", "מעלייתא", "היא", "והשתא", "הוא", "דהעלה", "חלודה"]
def paragraph12 : List String := ["ועוד", "תנן", "מצא", "שרץ", "שרוף", "על", "גבי", "הזיתים", "וכן", "מטלית", "המהומהם", "טהור", "שכל", "הטמאות", "כשעת", "מציאתן"]

def words : List String := paragraph11 ++ paragraph12
abbrev impureNow (wasImpure fitWhenFound : Bool) := wasImpure && fitWhenFound

theorem textualCase (x : Bool) :
    ((words.drop 1).take 7 = ["מחט", "שנמצאת", "מלאה", "חלודה", "או", "שבורה", "טהורה"]) ∧
    (impureNow true false = false ∧ impureNow true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (w : Bool) :
    ((words.drop 25).take 6 = ["מצא", "שרץ", "שרוף", "על", "גבי", "הזיתים"]) ∧
    (impureNow w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RustedNeedleAndBurnedCreature
