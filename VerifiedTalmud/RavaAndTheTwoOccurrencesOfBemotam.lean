import VerifiedTalmud.Catalog
/-! 74a:5–6. Treat each independent use as requiring a separate occurrence. Once one occurrence is needed for the distinction about moisture, moving from one occurrence to two frees exactly one. Under the assumption of distinct occurrences, accommodating both proposed readings leaves no space for a third claim without further evidence. -/
namespace Talmud.RavaAndTheTwoOccurrencesOfBemotam
open Catalog

def paragraph5 : List String := ["אמר", "ליה", "רב", "אדא", "בר", "אהבה", "לרבא", "והא", "קרא", "בשרצים", "כתיב", "אמר", "ליה", "אם", "אינו", "ענין", "לשרצים", "דלאו", "בני", "שחיטה", "נינהו", "תנהו", "ענין", "לבהמה"]
def paragraph6 : List String := ["ואכתי", "מבעי", "ליה", "כעין", "מיתה", "לחין", "מטמאים", "יבשים", "אין", "מטמאים", "תרי", "במותם", "כתיבי"]

def words : List String := paragraph5 ++ paragraph6
def room (occurrences otherUses : Nat) := occurrences - otherUses

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 1 = ["לרבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 4 = ["אם", "אינו", "ענין", "לשרצים"] ∧
     (words.drop 21).take 3 = ["תנהו", "ענין", "לבהמה"] ∧
     (words.drop 34).take 3 = ["תרי", "במותם", "כתיבי"]) ∧
    (room n 1 = 0 ∧ room (n+1) 1 = 1 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold room
  omega

theorem consequence (a b c : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 29).take 5 = ["לחין", "מטמאים", "יבשים", "אין", "מטמאים"] ∧
     (words.drop 34).take 3 = ["תרי", "במותם", "כתיבי"]) ∧
    (0 < a → 0 < b → a+b+c ≤ 2 → a = 1 ∧ b = 1 ∧ c = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RavaAndTheTwoOccurrencesOfBemotam
