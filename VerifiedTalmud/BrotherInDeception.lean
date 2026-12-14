import VerifiedTalmud.Catalog
/-! 13b:2–3. Her father is a swindler and Jacob would not be able to outwit him. The first flag says the father deceives, the second that the suitor can match him. Laban is meant by “my father” but not named here. Yes, when facing a deceiver: “with the crooked you show yourself subtle.” Righteousness does not change the rule; only the counterpart’s deceit permits it. -/
namespace Talmud.BrotherInDeception
open Catalog

def paragraph2 : List String := ["ומאי", "צניעות", "היתה", "בה", "ברחל", "דכתיב", "(בראשית", "כט,", "יב)", "ויגד", "יעקב", "לרחל", "כי", "אחי", "אביה", "הוא", "וכי", "אחי", "אביה", "הוא", "והלא", "בן", "אחות", "אביה", "הוא"]
def paragraph3 : List String := ["אלא", "אמר", "לה", "מינסבא", "לי", "אמרה", "ליה", "אין", "מיהו", "אבא", "רמאה", "הוא", "ולא", "יכלת", "ליה", "אמר", "לה", "אחיו", "אנא", "ברמאות", "אמרה", "ליה", "ומי", "שרי", "לצדיקי", "לסגויי", "ברמיותא", "אמר", "לה", "אין", "(שמואל", "ב", "כב,", "כז)", "עם", "נבר", "תתבר", "ועם", "עקש", "תתפל"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayOutwit (righteous facingDeceiver : Bool) : Bool := facingDeceiver
abbrev fearsDeceit (fatherDeceiver suitorMatches : Bool) : Bool := fatherDeceiver && !suitorMatches

def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 9).take 3 = ["ויגד", "יעקב", "לרחל"]) else
  if p = «rachel» then decide ((words.drop 10).take 3 = ["יעקב", "לרחל", "כי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «jacob» = true ∧
     inPassage «rachel» = true ∧
     (words.drop 33).take 7 = ["מיהו", "אבא", "רמאה", "הוא", "ולא", "יכלת", "ליה"]) ∧
    (fearsDeceit true false = true ∧ fearsDeceit f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (r : Bool) :
    (inPassage «jacob» = true ∧
     inPassage «rachel» = true ∧
     (words.drop 47).take 8 = ["ומי", "שרי", "לצדיקי", "לסגויי", "ברמיותא", "אמר", "לה", "אין"]) ∧
    (mayOutwit r true = true ∧ mayOutwit true false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BrotherInDeception
