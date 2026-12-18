import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 30a:7–8. The flags record that the conduct is seen and that something is said. The questioner reports the first without the second. Abaye answers with a second practice that is also seen and left alone. Compare the responses for a fixed observation. -/
namespace Talmud.UnprotestedCustoms
open Catalog

def paragraph7 : List String := ["א\"ל", "רבא", "בר", "רב", "חנין", "לאביי", "תנן", "אין", "מטפחין", "ואין", "מספקין", "ואין", "מרקדין", "והאידנא", "דקא", "חזינן", "דעבדן", "הכי", "ולא", "אמרינן", "להו", "ולא", "מידי"]
def paragraph8 : List String := ["אמר", "ליה", "ולטעמך", "הא", "דאמר", "(רבא)", "לא", "ליתיב", "איניש", "אפומא", "דלחיא", "דלמא", "מגנדר", "ליה", "חפץ", "ואתי", "לאתויי", "(ד'", "אמות", "ברה\"ר)", "והא", "הני", "נשי", "דשקלן", "חצבייהו", "ואזלן", "ויתבן", "אפומא", "דמבואה", "ולא", "אמרינן", "להו", "ולא", "מידי"]

def words : List String := paragraph7 ++ paragraph8
abbrev protest (seen spoken : Bool) := seen && spoken

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["לאביי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rava-b-rav-hanin» then decide ((paragraph7.drop 1).take 4 = ["רבא", "בר", "רב", "חנין"]) else
  if p = «rava» then decide ((paragraph8.drop 5).take 1 = ["(רבא)"]) else
  false

theorem textualCase (s p : Bool) :
    (participant «rava-b-rav-hanin» = true ∧
     participant «rava» = true) ∧
    ((inPassage «abaye» = true ∧
     (words.drop 7).take 6 = ["אין", "מטפחין", "ואין", "מספקין", "ואין", "מרקדין"] ∧
     (words.drop 18).take 5 = ["ולא", "אמרינן", "להו", "ולא", "מידי"]) ∧
    (protest s p = false ↔ s = false ∨ p = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (s p q : Bool) :
    (participant «rava-b-rav-hanin» = true ∧
     participant «rava» = true) ∧
    ((inPassage «abaye» = true ∧
     (words.drop 43).take 9 = ["והא", "הני", "נשי", "דשקלן", "חצבייהו", "ואזלן", "ויתבן", "אפומא", "דמבואה"]) ∧
    (protest s p = protest s q ↔ s = false ∨ p = q)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> cases q <;> decide

end Talmud.UnprotestedCustoms
