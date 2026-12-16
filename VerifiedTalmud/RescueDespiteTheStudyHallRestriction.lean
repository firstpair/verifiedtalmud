import VerifiedTalmud.Catalog
/-! 115a:3. For the sacred writings in the mishnah record rescue, reading and the duty of storage in order. Rescue applies to both classes. The class withheld from public reading still requires geniza under the opening reading of the mishnah. -/
namespace Talmud.RescueDespiteTheStudyHallRestriction
open Catalog

def words : List String := ["מתני׳", "כל", "כתבי", "הקדש", "מצילין", "אותן", "מפני", "הדליקה", "בין", "שקורין", "בהן", "ובין", "שאין", "קורין", "בהן", "אע\"פ", "שכתובים", "בכל", "לשון", "טעונים", "גניזה", "ומפני", "מה", "אין", "קורין", "בהם", "מפני", "ביטול", "בית", "המדרש:"]

abbrev status255 (publicReading : Bool) := (true, publicReading, true)

theorem textualCase (r : Bool) :
    ((words.drop 1).take 7 = ["כל", "כתבי", "הקדש", "מצילין", "אותן", "מפני", "הדליקה"] ∧
     (words.drop 8).take 7 = ["בין", "שקורין", "בהן", "ובין", "שאין", "קורין", "בהן"]) ∧
    ((status255 r).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 17).take 4 = ["בכל", "לשון", "טעונים", "גניזה"] ∧
     (words.drop 26).take 4 = ["מפני", "ביטול", "בית", "המדרש:"]) ∧
    ((status255 false).2 = (false,true) ∧ (status255 false).2.2 = (status255 true).2.2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RescueDespiteTheStudyHallRestriction
