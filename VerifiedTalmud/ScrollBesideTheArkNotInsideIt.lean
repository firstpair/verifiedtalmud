import VerifiedTalmud.Catalog
/-! 14a:14–15. It lay on the Philistines’ chest at the side of the Ark, not inside it; the flags mark beside and inside. The restrictive “except” serves to include something else; on the view of Rabbi Meir given in the English, the Ark held the two tablets and one more item. -/
namespace Talmud.ScrollBesideTheArkNotInsideIt
open Catalog

def paragraph14 : List String := ["וארגז", "ששיגרו", "בו", "פלשתים", "דורון", "לאלהי", "ישראל", "מונח", "מצדו", "שנאמר", "(שמואל", "א", "ו,", "ח)", "ואת", "כלי", "הזהב", "אשר", "השבותם", "לו", "אשם", "תשימו", "בארגז", "מצדו", "ושלחתם", "אותו", "והלך", "ועליו", "ס\"ת", "מונח", "שנאמר", "(דברים", "לא,", "כו)", "לקוח", "את", "ספר", "התורה", "הזה", "ושמתם", "אותו", "מצד", "ארון", "ברית", "ה'", "מצד", "הוא", "מונח", "ולא", "בתוכו"]
def paragraph15 : List String := ["ומה", "אני", "מקיים", "אין", "בארון", "רק", "לרבות"]

def words : List String := paragraph14 ++ paragraph15
abbrev placement (side : Bool) (inside : Bool) : Bool := side && !inside
abbrev arkHolds (tablets includedItem : Bool) : Nat := (if tablets then 2 else 0) + (if includedItem then 1 else 0)

theorem textualCase (s : Bool) :
    ((words.drop 45).take 5 = ["מצד", "הוא", "מונח", "ולא", "בתוכו"]) ∧
    (placement true false = true ∧ placement s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 50).take 7 = ["ומה", "אני", "מקיים", "אין", "בארון", "רק", "לרבות"]) ∧
    (arkHolds true true = 3 ∧ arkHolds true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScrollBesideTheArkNotInsideIt
