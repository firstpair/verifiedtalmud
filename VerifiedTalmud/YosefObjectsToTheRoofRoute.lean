import VerifiedTalmud.Catalog
/-! 130b:2. The proposed account of the Sages and the baraita agree only about the public road. Each of the other routes refutes the proposed permission. Permission even on the public road would differ from both restrictions. On the roofs the proposed distinction agrees with permission but conflicts with the baraita. -/
namespace Talmud.YosefObjectsToTheRoofRoute
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "יוסף", "שלא", "ברצון", "ר\"א", "אדרבה", "ר\"א", "הוא", "דשרי", "וכי", "תימא", "שלא", "ברצון", "ר\"א", "דשרי", "אפילו", "ברה\"ר", "אלא", "ברצון", "רבנן", "דאסרו", "דרך", "רה\"ר", "ושרו", "דרך", "גגות", "דרך", "חצירות", "וקרפיפות", "ומי", "שרי", "והתניא", "כשם", "שאין", "מביאין", "אותו", "דרך", "רה\"ר", "כך", "אין", "מביאין", "אותו", "לא", "דרך", "גגות", "ולא", "דרך", "קרפיפות", "ולא", "דרך", "חצירות"]

inductive Route where | publicRoad | roofs | courtyards | enclosures deriving DecidableEq
def proposed (r : Route) := decide (r ≠ .publicRoad)
def baraita (_r : Route) := false

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 1 = ["ר\"א"]) else
  false

theorem textualCase (r : Route) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 22).take 9 = ["דאסרו", "דרך", "רה\"ר", "ושרו", "דרך", "גגות", "דרך", "חצירות", "וקרפיפות"] ∧
     (words.drop 44).take 9 = ["לא", "דרך", "גגות", "ולא", "דרך", "קרפיפות", "ולא", "דרך", "חצירות"]) ∧
    (proposed r = baraita r ↔ r = .publicRoad) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 4 = ["אדרבה", "ר\"א", "הוא", "דשרי"] ∧
     (words.drop 34).take 10 = ["כשם", "שאין", "מביאין", "אותו", "דרך", "רה\"ר", "כך", "אין", "מביאין", "אותו"]) ∧
    (proposed .publicRoad = false ∧ baraita .publicRoad = false ∧ proposed .roofs = true ∧ baraita .roofs = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YosefObjectsToTheRoofRoute
