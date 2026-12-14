import VerifiedTalmud.Catalog
/-! 19a:1. The flags mark knowledge of impurity at the outset and becoming pure in between. With purification in between he never had definite knowledge, so he brings no offering. Rabbi Shimon is Rabbi Shimon bar Yoḥai. The flags mark Rabbi Shimon ben Yehuda’s report, which exempts in all the cases, and the present case, which Rabbi Shimon exempts in the first report. One is liable only where neither applies. -/
namespace Talmud.ShimonExemptsInThisCase
open Catalog

def words : List String := ["רבי", "שמעון", "פוטר", "בזו", "ר\"ש", "בן", "יהודה", "פוטר", "בכולן", "משום", "רבי", "שמעון"]

abbrev shimonLiable (knewAtStart purifiedBetween : Bool) : Bool := knewAtStart && !purifiedBetween
abbrev exempts (reportsAll thisCase : Bool) : Bool := reportsAll || thisCase

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 4 = ["רבי", "שמעון", "פוטר", "בזו"]) else
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 7).take 5 = ["פוטר", "בכולן", "משום", "רבי", "שמעון"]) else
  false

theorem textualCase (k p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-yehudah» = true ∧
     (words.drop 0).take 4 = ["רבי", "שמעון", "פוטר", "בזו"]) ∧
    (shimonLiable k p = true ↔ k = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases p <;> decide

theorem consequence (r t : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-yehudah» = true ∧
     (words.drop 4).take 5 = ["ר\"ש", "בן", "יהודה", "פוטר", "בכולן"]) ∧
    (exempts r t = false ↔ r = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

end Talmud.ShimonExemptsInThisCase
