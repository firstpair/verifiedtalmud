import VerifiedTalmud.Catalog
/-! 39b:7–11. The cited lines list the Garden of Eden, Gehenna, the Throne of Glory, the Temple and the name of the Messiah, each with a verse. The name of the Messiah closes the cited lines, derived from “May his name endure forever”. -/
namespace Talmud.FiveCreatedBeforeTheWorld
open Catalog

def paragraph7 : List String := ["גן", "עדן", "דכתיב", "(בראשית", "ב,", "ח)", "ויטע", "ה'", "אלהים", "גן", "בעדן", "מקדם", "וגו'"]
def paragraph8 : List String := ["גיהנם", "דכתיב", "(ישעיהו", "ל,", "לג)", "כי", "ערוך", "מאתמול", "תפתה"]
def paragraph9 : List String := ["כסא", "כבוד", "דכתיב", "(תהלים", "צג,", "ב)", "נכון", "כסאך", "מאז"]
def paragraph10 : List String := ["בית", "המקדש", "דכתיב", "(ירמיהו", "יז,", "יב)", "כסא", "כבוד", "מרום", "מראשון"]
def paragraph11 : List String := ["שמו", "של", "משיח", "דכתיב", "(תהלים", "עב,", "יז)", "יהי", "שמו", "לעולם", "וגו'"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev createdFirst : List String := ["גן עדן", "גיהנם", "כסא כבוד", "בית המקדש", "שמו של משיח"]

theorem textualCase  :
    ((words.drop 0).take 3 = ["גן", "עדן", "דכתיב"]) ∧
    (createdFirst.length = 5 ∧ createdFirst.head? = some "גן עדן") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 4 = ["שמו", "של", "משיח", "דכתיב"]) ∧
    (createdFirst.getLast? = some "שמו של משיח" ∧ "גיהנם" ∈ createdFirst) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveCreatedBeforeTheWorld
