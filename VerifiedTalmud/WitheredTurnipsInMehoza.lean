import VerifiedTalmud.Catalog
/-! 40a:3–4. The reply is that the exchange never took place. The second flag marks that denial. They were withered, so they had surely been pulled up the day before. The day of arrival does not change this. -/
namespace Talmud.WitheredTurnipsInMehoza
open Catalog

def paragraph3 : List String := ["והא", "אשכחיה", "רב", "ששת", "לרבה", "בר", "שמואל", "וא\"ל", "לא", "היו", "דברים", "מעולם"]
def paragraph4 : List String := ["ההוא", "ליפתא", "דאתי", "למחוזא", "נפק", "רבא", "חזיא", "דכמישא", "שרא", "רבא", "למיזבן", "מיניה", "אמר", "הא", "ודאי", "מאיתמול", "נעקרה"]

def words : List String := paragraph3 ++ paragraph4
abbrev counts (meetingReported exchangeDenied : Bool) := meetingReported && !exchangeDenied
abbrev mayBuy (withered arrivedToday : Bool) := withered

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 3 = ["רב", "ששת", "לרבה"]) else
  if p = «rabbah-bar-shmuel» then decide ((words.drop 4).take 3 = ["לרבה", "בר", "שמואל"]) else
  if p = «rava» then decide ((words.drop 16).take 2 = ["נפק", "רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 4 = ["לא", "היו", "דברים", "מעולם"]) ∧
    (counts m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (w t : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 6 = ["חזיא", "דכמישא", "שרא", "רבא", "למיזבן", "מיניה"]) ∧
    (mayBuy w t = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> decide

end Talmud.WitheredTurnipsInMehoza
