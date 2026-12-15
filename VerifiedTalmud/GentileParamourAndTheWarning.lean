import VerifiedTalmud.Catalog
/-! 26b:6–7. The first flag marks a gentile paramour, the second harlotry that newly forbids her. One might think the warning applies only where the act forbids her, but it applies to a gentile too. The first flag marks one who can marry her, the second a gentile. Following Rabbi Yoḥanan, a gentile disqualifies her through intercourse although he cannot marry her. -/
namespace Talmud.GentileParamourAndTheWarning
open Catalog

def paragraph6 : List String := ["מקנין", "על", "ידו", "פשיטא", "מהו", "דתימא", "נטמאה", "נטמאה", "שתי", "פעמים", "אחד", "לבעל", "ואחד", "לבועל", "היכא", "דקמיתסרא", "בהא", "זנות", "אבל", "הא", "הואיל", "ואסורה", "וקיימא", "אימא", "לא", "קמשמע", "לן"]
def paragraph7 : List String := ["ופוסל", "בתרומה", "פשיטא", "מהו", "דתימא", "(ויקרא", "כב,", "יב)", "ובת", "כהן", "כי", "תהיה", "לאיש", "זר", "אמר", "רחמנא", "דבר", "הויה", "אין", "דלאו", "בר", "הויה", "לא", "קמשמע", "לן", "דפסיל", "מדרבי", "יוחנן"]

def words : List String := paragraph6 ++ paragraph7
abbrev warningApplies (gentileParamour newlyForbidden : Bool) : Bool := newlyForbidden || gentileParamour
abbrev disqualifies (canMarry gentile : Bool) : Bool := canMarry || gentile

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 53).take 2 = ["מדרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["מקנין", "על", "ידו", "פשיטא"]) ∧
    (warningApplies true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 50).take 5 = ["קמשמע", "לן", "דפסיל", "מדרבי", "יוחנן"]) ∧
    (disqualifies c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GentileParamourAndTheWarning
