import VerifiedTalmud.Catalog
/-! 14a:2–3. Consider susceptibility through status as a handle. Under either explanation trampling suffices for the first view. Preserve Yose’s dissent on the cited treatment. Compare mere unbinding with actual trampling. Unbinding indicates discarded intent without changing the stalks themselves. -/
namespace Talmud.UndoingTheStatusOfFoodHandles
open Catalog

def paragraph2 : List String := ["וכי", "תימא", "הני", "מילי", "כלים", "דחשיבי", "אבל", "ידות", "דלצורך", "אכילה", "נינהו", "במחשבה", "נעשה", "ובמחשבה", "סלקא", "והתנן", "כל", "ידות", "האוכלין", "שבססן", "בגורן", "טהורות", "(ור'", "יוסי", "מטמא)"]
def paragraph3 : List String := ["בשלמא", "למאן", "דאמר", "בססן", "התיר", "אגודן", "שפיר", "אלא", "למאן", "דאמר", "מאי", "בססן", "בססן", "ממש", "מאי", "איכא", "למימר"]

def words : List String := paragraph2 ++ paragraph3
abbrev susceptible (yose requiresAction trampled : Bool) := yose || (requiresAction && !trampled)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 23).take 1 = ["יוסי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 16).take 6 = ["כל", "ידות", "האוכלין", "שבססן", "בגורן", "טהורות"] ∧
     (words.drop 23).take 2 = ["יוסי", "מטמא)"]) ∧
    (susceptible false r true = false ∧ susceptible true r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 29).take 3 = ["התיר", "אגודן", "שפיר"] ∧
     (words.drop 37).take 5 = ["בססן", "ממש", "מאי", "איכא", "למימר"]) ∧
    ((susceptible false false t ≠ susceptible false true t) ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.UndoingTheStatusOfFoodHandles
