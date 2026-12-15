import VerifiedTalmud.Catalog
/-! 96b:3–5. Fix private and public as the two domain types and assume all other conditions for liability. Exclude carrying within a domain. Track primary status for carrying out. The reverse crossing is derivative. -/
namespace Talmud.ReversingTheDirectionOfTransfer
open Catalog

def paragraph3 : List String := ["כתיב", "הכא", "ויעבירו", "קול", "במחנה", "וכתיב", "התם", "(ויקרא", "כה,", "ט)", "והעברת", "שופר", "תרועה", "מה", "להלן", "ביום", "אסור", "אף", "כאן", "ביום", "אסור"]
def paragraph4 : List String := ["אשכחן", "הוצאה", "הכנסה", "מנלן", "סברא", "היא", "מכדי", "מרשות", "לרשות", "הוא", "מה", "לי", "אפוקי", "ומה", "לי", "עיולי", "מיהו", "הוצאה", "אב", "הכנסה", "תולדה"]
def paragraph5 : List String := ["ומכדי", "אהא", "מיחייב", "ואהא", "מיחייב", "אמאי", "קרי", "לה", "האי", "אב", "ואמאי", "קרי", "לה", "האי", "תולדה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev liable (startPrivate endPrivate : Bool) := startPrivate != endPrivate
abbrev primary (startPrivate endPrivate : Bool) := startPrivate && !endPrivate

theorem textualCase (a b : Bool) :
    ((words.drop 27).take 10 = ["מכדי", "מרשות", "לרשות", "הוא", "מה", "לי", "אפוקי", "ומה", "לי", "עיולי"]) ∧
    (liable a b = liable b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 38).take 4 = ["הוצאה", "אב", "הכנסה", "תולדה"] ∧
     (words.drop 43).take 4 = ["אהא", "מיחייב", "ואהא", "מיחייב"]) ∧
    (primary a b ≠ primary b a ↔ liable a b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ReversingTheDirectionOfTransfer
