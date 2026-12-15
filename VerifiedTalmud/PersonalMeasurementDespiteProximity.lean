import VerifiedTalmud.Catalog
/-! 45a:2. Separate personal attendance from the performance of measurement. Proximity is deliberately immaterial. Even when the nearest town is evident, measurement remains an act required in its own right. -/
namespace Talmud.PersonalMeasurementDespiteProximity
open Catalog

def words : List String := ["ההוא", "מיבעי", "ליה", "לכדתניא", "ויצאו", "הן", "ולא", "שלוחיהן", "ומדדו", "שאפי'", "נמצא", "בעליל", "לעיר", "היו", "מודדין", "שמצוה", "לעסוק", "במדידה"]

abbrev satisfies66 (personal measured obvious : Bool) := personal && measured && (!obvious || (words.drop (words.idxOf "בעליל")).take 4 == ["בעליל","לעיר","היו","מודדין"])

theorem textualCase (clear : Bool) :
    ((words.drop 4).take 4 = ["ויצאו", "הן", "ולא", "שלוחיהן"]) ∧
    (satisfies66 false true clear = false ∧ satisfies66 true true clear = true) := by
  refine ⟨by decide, ?_⟩
  cases clear <;> decide

theorem consequence (m : Bool) :
    ((words.drop 8).take 10 = ["ומדדו", "שאפי'", "נמצא", "בעליל", "לעיר", "היו", "מודדין", "שמצוה", "לעסוק", "במדידה"]) ∧
    (satisfies66 true m true = m ∧ satisfies66 true m true = satisfies66 true m false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PersonalMeasurementDespiteProximity
