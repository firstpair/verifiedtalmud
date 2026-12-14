import VerifiedTalmud.Catalog
/-! 18b:13–15. Count each brother once. Each flag records levirate marriage with one of the two women. He may marry either one and must release the other. -/
namespace Talmud.NotBothInLevirateMarriage
open Catalog

def paragraph13 : List String := ["מאי", "היא", "דתנן", "שלשה", "אחין", "נשואין", "שלש", "נשים", "נכריות", "ומת", "אחד", "מהם", "ועשה", "בה", "שני", "מאמר", "ומת", "הרי", "אלו", "חולצות", "ולא", "מתייבמות"]
def paragraph14 : List String := ["שנאמר", "(דברים", "כה,", "ה)", "ומת", "אחד", "מהם", "יבמה", "יבא", "עליה", "מי", "שעליה", "זיקת", "יבם", "אחד", "ולא", "שעליה", "זיקת", "שני", "יבמין"]
def paragraph15 : List String := ["רבי", "שמעון", "אומר", "מייבם", "לאיזהו", "מהן", "שירצה", "חולץ", "לשניה", "יבומי", "תרוייהו", "לא", "דדלמא", "יש", "זיקה", "והוו", "שני", "יבמות", "הבאות"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev allowed (marriesFirst marriesSecond : Bool) := !(marriesFirst && marriesSecond)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 43).take 1 = ["שמעון"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 6 = ["שלשה", "אחין", "נשואין", "שלש", "נשים", "נכריות"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 45).take 6 = ["מייבם", "לאיזהו", "מהן", "שירצה", "חולץ", "לשניה"]) ∧
    (allowed a b = false ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NotBothInLevirateMarriage
