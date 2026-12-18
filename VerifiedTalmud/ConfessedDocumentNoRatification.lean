import VerifiedTalmud.Catalog
/-! 154b:7. The flag says whether one follows Rabbi Meir. No ratification. -/
namespace Talmud.ConfessedDocumentNoRatification
open Catalog

def words : List String := ["לימא", "ר'", "מאיר", "היא", "דאמר", "מודה", "בשטר", "שכתבו", "אינו", "צריך", "לקיימו", "ולא", "רבנן"]

abbrev ratify3404 (meir : Bool) : Bool := !meir

theorem textualCase  :
    ((words.drop 0).take 4 = ["לימא", "ר'", "מאיר", "היא"]) ∧
    (ratify3404 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 7 = ["דאמר", "מודה", "בשטר", "שכתבו", "אינו", "צריך", "לקיימו"]) ∧
    (ratify3404 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConfessedDocumentNoRatification
