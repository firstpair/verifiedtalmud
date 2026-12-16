import VerifiedTalmud.Catalog
/-! 27a:12–13. The inference depends on a genuine need to extend the scope by the word or. Prior inclusion would remove that need. In this reading the cases can already be separated. The argument still requires that benefit to others need its own inclusion. -/
namespace Talmud.TheTwoProposedUsesOfOr
open Catalog

def paragraph12 : List String := ["אלא", "מדאיצטריך", "או", "לרבות", "הטבת", "אחרים", "ש\"מ", "בדבר", "הרשות", "כתיבי", "דאי", "ס\"ד", "בדבר", "מצוה", "כתיבי", "השתא", "הרעת", "אחרים", "איתרבי", "הטבת", "אחרים", "מיבעיא"]
def paragraph13 : List String := ["והאי", "או", "מיבעי", "ליה", "לחלק", "לחלק", "לא", "צריך", "קרא"]

def words : List String := paragraph12 ++ paragraph13
abbrev available113 (alreadyIncluded neededToSeparate : Bool) := !alreadyIncluded && !neededToSeparate

theorem textualCase (s : Bool) :
    ((words.drop 1).take 5 = ["מדאיצטריך", "או", "לרבות", "הטבת", "אחרים"] ∧
     (words.drop 15).take 7 = ["השתא", "הרעת", "אחרים", "איתרבי", "הטבת", "אחרים", "מיבעיא"]) ∧
    (available113 true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    ((words.drop 22).take 5 = ["והאי", "או", "מיבעי", "ליה", "לחלק"] ∧
     (words.drop 27).take 4 = ["לחלק", "לא", "צריך", "קרא"]) ∧
    (available113 a false = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheTwoProposedUsesOfOr
