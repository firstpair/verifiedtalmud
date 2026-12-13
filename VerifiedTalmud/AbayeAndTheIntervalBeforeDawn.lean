import VerifiedTalmud.Catalog
/-! 20a:14–15. In Abaye’s answer, the interval from cockcrow until dawn is an exception to overnight invalidation. Applying the exception changes the unqualified test precisely when both the overnight rule and the exception are relevant. Compare the qualified overnight test with continued validity over the interval under discussion. A disagreement is observable only where an overnight boundary matters and the exception is absent. -/
namespace Talmud.AbayeAndTheIntervalBeforeDawn
open Catalog

def paragraph14 : List String := ["למאן", "אי", "לרבי", "האמר", "פסלה", "לינה", "אי", "לרבי", "אלעזר", "בר\"ש", "האמר", "אין", "צריך", "לקדש", "אפי'", "מיכן", "ועד", "עשרה", "ימים"]
def paragraph15 : List String := ["אמר", "אביי", "לעולם", "לרבי", "ולינה", "דרבנן", "היא", "ומודי", "דמקרות", "הגבר", "ועד", "צפרא", "לא", "פסלה", "לינה"]

def words : List String := paragraph14 ++ paragraph15
def valid (night fromCall : Bool) := !night || fromCall

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 20).take 1 = ["אביי"]) else
  if p = «rabi» then decide ((words.drop 2).take 1 = ["לרבי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 7).take 3 = ["לרבי", "אלעזר", "בר\"ש"]) else
  false

theorem textualCase (n c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 4).take 2 = ["פסלה", "לינה"] ∧
     (words.drop 19).take 4 = ["אמר", "אביי", "לעולם", "לרבי"] ∧
     (words.drop 26).take 8 = ["ומודי", "דמקרות", "הגבר", "ועד", "צפרא", "לא", "פסלה", "לינה"]) ∧
    (valid n c ≠ (!n) ↔ n = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases c <;> decide

theorem consequence (n c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 11).take 3 = ["אין", "צריך", "לקדש"] ∧
     (words.drop 16).take 3 = ["ועד", "עשרה", "ימים"] ∧
     (words.drop 23).take 3 = ["ולינה", "דרבנן", "היא"]) ∧
    (valid n c ≠ true ↔ n = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases c <;> decide

end Talmud.AbayeAndTheIntervalBeforeDawn
