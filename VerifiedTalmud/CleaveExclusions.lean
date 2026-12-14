import VerifiedTalmud.Catalog
/-! 58a:8–9. Count a male, another man’s wife, and animals. Reading it literally would add nothing, since a male is already excluded by “and shall cleave”. -/
namespace Talmud.CleaveExclusions
open Catalog

def paragraph8 : List String := ["(בראשית", "ב,", "כד)", "ודבק", "ולא", "בזכר", "(בראשית", "ב,", "כד)", "באשתו", "ולא", "באשת", "חבירו", "(בראשית", "ב,", "כד)", "והיו", "לבשר", "אחד", "מי", "שנעשים", "בשר", "אחד", "יצאו", "בהמה", "וחיה", "שאין", "נעשין", "בשר", "אחד"]
def paragraph9 : List String := ["אמר", "מר", "רבי", "אליעזר", "אומר", "אביו", "אחות", "אביו", "אימא", "אביו", "ממש", "היינו", "ודבק", "ולא", "בזכר"]

def words : List String := paragraph8 ++ paragraph9
abbrev addsTeaching (literalFather : Bool) := !literalFather

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 32).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 3 = ["ולא", "באשת", "חבירו"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 35).take 3 = ["אביו", "אחות", "אביו"]) ∧
    (addsTeaching l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.CleaveExclusions
