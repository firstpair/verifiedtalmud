import VerifiedTalmud.Catalog
/-! 3b:6. The two versions pair Hillel with Rabban Yoḥanan ben Zakkai and Rabbi with Rabbi Yoḥanan. In these reports fixing the teacher determines the named pupil, even though the other pupil remains anonymous. Each teacher belongs with one named student. Exchanging students between reports preserves a valid pair only if the original reports already agree on teacher. This does not assign the two formulations of the question to individual students. -/
namespace Talmud.HillelAndTheTwoVersionsOfTheStudents
open Catalog

def words : List String := ["הנהו", "תרי", "תלמידי", "דהוו", "יתבי", "קמיה", "דהלל", "וחד", "מינייהו", "רבן", "יוחנן", "בן", "זכאי", "ואמרי", "לה", "קמיה", "דרבי", "וחד", "מינייהו", "רבי", "יוחנן", "חד", "אמר", "מפני", "מה", "בוצרין", "בטהרה", "ואין", "מוסקין", "בטהרה", "וחד", "אמר", "מפני", "מה", "בוצרין", "בטהרה", "ומוסקין", "בטומאה", "אמר", "מובטח", "אני", "בזה", "שמורה", "הוראה", "בישראל", "ולא", "היה", "ימים", "מועטים", "עד", "שהורה", "הוראה", "בישראל"]

def version (teacher pupil : Person) :=
  (teacher = «hillel» ∧ pupil = «rabban-yochanan-b-zakkai») ∨ (teacher = «rabi» ∧ pupil = «rabbi-yochanan-b-napacha»)

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 6).take 1 = ["דהלל"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 9).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  if p = «rabi» then decide ((words.drop 16).take 1 = ["דרבי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (t a b : Person) :
    (inPassage «hillel» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 8 = ["קמיה", "דהלל", "וחד", "מינייהו", "רבן", "יוחנן", "בן", "זכאי"] ∧
     (words.drop 13).take 8 = ["ואמרי", "לה", "קמיה", "דרבי", "וחד", "מינייהו", "רבי", "יוחנן"]) ∧
    (version t a → version t b → a = b) := by
  refine ⟨by decide, ?_⟩
  have h : «hillel» ≠ «rabi» := by decide
  unfold version
  grind

theorem consequence (t u a b : Person) :
    (inPassage «hillel» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 9 = ["חד", "אמר", "מפני", "מה", "בוצרין", "בטהרה", "ואין", "מוסקין", "בטהרה"] ∧
     (words.drop 30).take 8 = ["וחד", "אמר", "מפני", "מה", "בוצרין", "בטהרה", "ומוסקין", "בטומאה"]) ∧
    (version t a → version u b → (version t b ↔ t = u)) := by
  refine ⟨by decide, ?_⟩
  have h : «hillel» ≠ «rabi» := by decide
  have k : «rabban-yochanan-b-zakkai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold version
  grind

end Talmud.HillelAndTheTwoVersionsOfTheStudents
