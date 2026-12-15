import VerifiedTalmud.Catalog
/-! 55a:13–15. The first flag marks the wife of a paternal brother, the second that she has no children. Without children she is permitted to him through levirate marriage; with children she is not. The flags are as before. One might compare her to the paternal brother’s widow, but the verse “she is” teaches that she remains in her prohibition, children or not. -/
namespace Talmud.MaternalBrothersWifeRemainsForbidden
open Catalog

def paragraph13 : List String := ["אי", "נמי", "אין", "לה", "בנים", "אין", "יש", "לה", "בנים", "לא", "ולאו", "הבא", "מכלל", "עשה", "עשה"]
def paragraph14 : List String := ["כתב", "קרא", "אחרינא", "(ויקרא", "כ,", "כא)", "ערות", "אחיו", "גלה"]
def paragraph15 : List String := ["ואימא", "אשת", "אח", "מן", "האם", "כאשת", "אח", "מן", "האב", "מה", "אשת", "אח", "מן", "האב", "לאחר", "מיתת", "בעלה", "שריא", "אף", "אשת", "אח", "מן", "האם", "לאחר", "מיתת", "בעלה", "שריא", "אמר", "קרא", "היא", "בהוייתה", "תהא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev permitted (paternal childless : Bool) : Bool := paternal && childless

theorem textualCase (c : Bool) :
    ((words.drop 0).take 10 = ["אי", "נמי", "אין", "לה", "בנים", "אין", "יש", "לה", "בנים", "לא"]) ∧
    (permitted true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 51).take 5 = ["אמר", "קרא", "היא", "בהוייתה", "תהא"]) ∧
    (permitted false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MaternalBrothersWifeRemainsForbidden
