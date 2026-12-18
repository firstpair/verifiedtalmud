import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 112b:18–19. Compare excommunication with the written instrument imposing a scribe’s fee. The agent’s special evidentiary standing is restricted to the former. For the qualification stated on this page, either messenger can relay the date when the defendant is away. Further conditions are held fixed. -/
namespace Talmud.TheMessengerAndTheScribesFee
open Catalog

def paragraph18 : List String := ["אמר", "רבינא", "האי", "שלוחא", "דרבנן", "מהימנינן", "ליה", "כבי", "תרי", "וה\"מ", "לשמתא", "אבל", "לפתיחא", "כיון", "דממונא", "קא", "מחסר", "ליה", "דקא", "בעי", "ליה", "למיתב", "ליה", "זוזי", "לספרא", "לא"]
def paragraph19 : List String := ["אמר", "רבינא", "יהבינן", "זימנא", "אפומא", "דאיתתא", "ואפומא", "דשיבבי", "ולא", "אמרן", "אלא", "דליתיה", "במתא"]

def words : List String := paragraph18 ++ paragraph19
abbrev enough152 (agent written : Bool) := agent && !written
abbrev relay152 (away woman neighbor : Bool) := away && (woman || neighbor)


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((paragraph18.drop 1).take 1 = ["רבינא"]) else
  false

theorem textualCase (w : Bool) :
    (participant «ravina-unspecified» = true) ∧
    (((words.drop 3).take 6 = ["שלוחא", "דרבנן", "מהימנינן", "ליה", "כבי", "תרי"] ∧
     (words.drop 9).take 4 = ["וה\"מ", "לשמתא", "אבל", "לפתיחא"] ∧
     (words.drop 23).take 3 = ["זוזי", "לספרא", "לא"]) ∧
    (enough152 true w = true ↔ w = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a : Bool) :
    (participant «ravina-unspecified» = true) ∧
    (((words.drop 28).take 6 = ["יהבינן", "זימנא", "אפומא", "דאיתתא", "ואפומא", "דשיבבי"] ∧
     (words.drop 34).take 5 = ["ולא", "אמרן", "אלא", "דליתיה", "במתא"]) ∧
    (relay152 a true false = relay152 a false true ∧ relay152 a true false = a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheMessengerAndTheScribesFee
