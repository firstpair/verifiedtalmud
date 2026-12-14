import VerifiedTalmud.Catalog
/-! 6a:12–15. The flags mark a menstruating woman and a woman after childbirth; all others immerse by day. Both impurities are stated to last seven days, so the comparison concerns their impurity rather than their immersion. -/
namespace Talmud.ImmersionByDayOrNight
open Catalog

def paragraph12 : List String := ["מיתיבי", "כל", "חייבי", "טבילות", "טבילתן", "ביום", "נדה", "ויולדת", "טבילתן", "בלילה", "נדה", "אין", "בועל", "נדה", "לא"]
def paragraph13 : List String := ["נדה", "וכל", "דאתי", "מרבוייא"]
def paragraph14 : List String := ["מיתיבי", "בעל", "קרי", "כמגע", "שרץ", "בועל", "נדה", "כטמא", "מת", "מאי", "לאו", "לטבילה", "לא", "לטומאתן"]
def paragraph15 : List String := ["טומאתן", "בהדיא", "כתיב", "בהו", "האי", "טומאת", "שבעה", "כתיב", "ביה", "והאי", "טומאת", "שבעה", "כתיב", "ביה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev immerseAtNight (niddah yoledet : Bool) := niddah || yoledet
abbrev sameImpurity (first second : Nat) : Prop := first = second

theorem textualCase (n y : Bool) :
    ((words.drop 1).take 9 = ["כל", "חייבי", "טבילות", "טבילתן", "ביום", "נדה", "ויולדת", "טבילתן", "בלילה"]) ∧
    (immerseAtNight n y = false ↔ n = false ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases y <;> decide

theorem consequence (n b : Nat) :
    ((words.drop 37).take 5 = ["האי", "טומאת", "שבעה", "כתיב", "ביה"]) ∧
    (n = 7 → b = 7 → sameImpurity n b) := by
  refine ⟨by decide, ?_⟩
  unfold sameImpurity
  omega

end Talmud.ImmersionByDayOrNight
