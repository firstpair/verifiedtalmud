import VerifiedTalmud.Catalog
/-! 105b:5. The school of Rabbi Yannai. Four kav. -/
namespace Talmud.FourKavForPrayer
open Catalog

def words : List String := ["אמרי", "דבי", "ר'", "ינאי", "לתפלה", "ולתפילין", "ד'", "קבין"]

abbrev kavs3489 : Nat := 4

theorem textualCase  :
    ((words.drop 0).take 4 = ["אמרי", "דבי", "ר'", "ינאי"]) ∧
    (kavs3489 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["לתפלה", "ולתפילין", "ד'", "קבין"]) ∧
    (kavs3489 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourKavForPrayer
