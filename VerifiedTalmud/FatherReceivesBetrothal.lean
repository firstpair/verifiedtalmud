import VerifiedTalmud.Catalog
/-! 3b:7–8. A true flag marks a daughter who is a minor or a maiden. Rav derives the rule from the maidservant. The Gemara asks why the verse about her youth does not suffice. -/
namespace Talmud.FatherReceivesBetrothal
open Catalog

def paragraph7 : List String := ["ואימא", "ה\"מ", "קטנה", "דלית", "לה", "יד", "לקבל", "קידושין", "אבל", "נערה", "דאית", "לה", "יד", "לקבל", "קידושין", "תקדיש", "איהי", "נפשה", "ותשקול", "כספא", "אמר", "קרא", "(במדבר", "ל,", "יז)", "בנעוריה", "בית", "אביה", "כל", "שבח", "נעורים", "לאביה"]
def paragraph8 : List String := ["ואלא", "הא", "דאמר", "רב", "הונא", "אמר", "רב", "מנין", "שמעשה", "הבת", "לאב", "שנאמר", "(שמות", "כא,", "ז)", "וכי", "ימכור", "איש", "את", "בתו", "לאמה", "מה", "אמה", "מעשה", "ידיה", "לרבה", "אף", "בת", "נמי", "מעשה", "ידיה", "לאביה", "תיפוק", "ליה", "מבנעוריה", "בית", "אביה"]

def words : List String := paragraph7 ++ paragraph8
abbrev toFather (minorOrMaiden : Bool) := minorOrMaiden

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 36).take 1 = ["הונא"]) else
  if p = «rav» then decide ((words.drop 37).take 3 = ["אמר", "רב", "מנין"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 28).take 4 = ["כל", "שבח", "נעורים", "לאביה"]) ∧
    (toFather d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 53).take 11 = ["מה", "אמה", "מעשה", "ידיה", "לרבה", "אף", "בת", "נמי", "מעשה", "ידיה", "לאביה"]) ∧
    (toFather a = toFather b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FatherReceivesBetrothal
