import VerifiedTalmud.Catalog
/-! 93b:20–21. Rav: the mishna speaks of an armed bandit; against an unarmed shepherd he is beyond the watchman’s power. When both are armed it is again man against man, so the question is whether the shepherd must risk himself as the bandit does. -/
namespace Talmud.ArmedBanditAndShepherd
open Catalog

def paragraph20 : List String := ["הלסטים", "הרי", "זה", "אונס", "אמאי", "לוקי", "גברא", "להדי", "גברא", "אמר", "רב", "בלסטים", "מזויין"]
def paragraph21 : List String := ["איבעיא", "להו", "לסטים", "מזויין", "ורועה", "מזויין", "מהו", "מי", "אמרינן", "אוקי", "גברא", "להדי", "גברא", "או", "דלמא", "האי", "מסר", "נפשיה", "והאי", "לא", "מסר", "נפשיה", "מסתברא", "דהאי", "מסר", "נפשיה", "והאי", "לא", "מסר", "נפשיה", "אמר", "ליה", "אביי", "לרבא", "אשכחיה", "רועה", "ואמר", "ליה", "גנבא", "סריא", "בדוכתא", "פלניא", "יתיבינן"]

def words : List String := paragraph20 ++ paragraph21
abbrev exempt (banditArmed shepherdArmed : Bool) := banditArmed && !shepherdArmed
abbrev evenlyMatched (banditArmed shepherdArmed : Bool) := banditArmed == shepherdArmed

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 9).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 9).take 4 = ["אמר", "רב", "בלסטים", "מזויין"]) ∧
    (exempt b false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 15).take 5 = ["לסטים", "מזויין", "ורועה", "מזויין", "מהו"]) ∧
    (evenlyMatched a a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ArmedBanditAndShepherd
