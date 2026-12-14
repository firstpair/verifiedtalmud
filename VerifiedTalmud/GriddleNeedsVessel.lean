import VerifiedTalmud.Catalog
/-! 51a:2–4. Because it requires a sanctified vessel, an offering baked the day before is disqualified by staying overnight. Let t be the tenths of flour and oil the logs of oil at three logs per tenth. -/
namespace Talmud.GriddleNeedsVessel
open Catalog

def paragraph2 : List String := ["רבא", "אמר", "(ויקרא", "ו,", "יד)", "על", "מחבת", "מלמד", "שטעונה", "כלי", "ואי", "אפי", "לה", "מאתמול", "איפסיל", "ליה", "בלינה", "תניא", "כוותיה", "דרבא", "על", "מחבת", "מלמד", "שטעונה", "כלי"]
def paragraph3 : List String := ["בשמן", "להוסיף", "לה", "שמן", "ואיני", "יודע", "כמה"]
def paragraph4 : List String := ["הריני", "דן", "נאמר", "כאן", "שמן", "ונאמר", "להלן", "במנחת", "נסכים", "שמן", "מה", "להלן", "שלשת", "לוגין", "לעשרון", "אף", "כאן", "שלשת", "לוגין", "לעשרון"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev fit (bakedYesterday : Bool) := !bakedYesterday

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 7 = ["ואי", "אפי", "לה", "מאתמול", "איפסיל", "ליה", "בלינה"]) ∧
    (fit y = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (oil t : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 42).take 10 = ["מה", "להלן", "שלשת", "לוגין", "לעשרון", "אף", "כאן", "שלשת", "לוגין", "לעשרון"]) ∧
    (oil = 3*t → (t = 1 → oil = 3) ∧ (t = 2 → oil = 6)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GriddleNeedsVessel
