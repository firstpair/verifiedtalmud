import VerifiedTalmud.Catalog
/-! 43b:2. No fine on admission. No payment. -/
namespace Talmud.NoFineOnOwnAdmission
open Catalog

def words : List String := ["גבי", "עבד", "שאינו", "משלם", "קנס", "ע\"פ", "עצמו", "והיכי", "דמי", "דאי", "אתו", "עדים", "ואסהידו", "ביה", "דקטל", "ולא", "ידעי", "אי", "תם", "הוה", "אי", "מועד", "הוה", "ואמר", "מריה", "מועד", "הוא", "לא", "משתלם", "קנס", "ע\"פ", "עצמו", "היכא", "דליכא", "עדים", "לא", "משלם", "דמים"]

abbrev fine4288 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 7 = ["גבי", "עבד", "שאינו", "משלם", "קנס", "ע\"פ", "עצמו"]) ∧
    (fine4288 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 6 = ["היכא", "דליכא", "עדים", "לא", "משלם", "דמים"]) ∧
    (fine4288 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoFineOnOwnAdmission
