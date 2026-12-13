import VerifiedTalmud.Catalog
/-! 33a:9. Both proposed accounts of Rav Pappa yield the same decision in a stringent application. Only the lenient application distinguishes them. Among the two proposals, applying the rule in both directions would establish the stronger reading. The text leaves this open. -/
namespace Talmud.RavPappaAndTheUnresolvedLeniency
open Catalog

def words : List String := ["דרב", "פפא", "גופא", "מיבעיא", "ליה", "מיפשיט", "פשיט", "ליה", "דאין", "דחוי", "אצל", "מצות", "לא", "שנא", "לקולא", "ולא", "שנא", "לחומרא", "או", "דלמא", "ספוקי", "מספקא", "ליה", "לחומרא", "אמרינן", "לקולא", "לא", "אמרינן", "תיקו"]

def applyRule (certain stringent : Bool) := certain || stringent

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["דרב", "פפא"]) else
  false

theorem textualCase (stringent : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 12).take 6 = ["לא", "שנא", "לקולא", "ולא", "שנא", "לחומרא"] ∧
     (words.drop 23).take 5 = ["לחומרא", "אמרינן", "לקולא", "לא", "אמרינן"]) ∧
    (applyRule true stringent = applyRule false stringent ↔ stringent = true) := by
  refine ⟨by decide, ?_⟩
  cases stringent <;> decide

theorem consequence (certain : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 18).take 5 = ["או", "דלמא", "ספוקי", "מספקא", "ליה"] ∧
     (words.drop 28).take 1 = ["תיקו"]) ∧
    ((applyRule certain true = true ∧ applyRule certain false = true) ↔ certain = true) := by
  refine ⟨by decide, ?_⟩
  cases certain <;> decide

end Talmud.RavPappaAndTheUnresolvedLeniency
