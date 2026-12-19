import VerifiedTalmud.Catalog
/-! 30a:4. Asked. Witnesses. -/
namespace Talmud.TwoMenStand
open Catalog

def words : List String := ["גמ׳", "מנהני", "מילי", "דת\"ר", "(דברים", "יט,", "יז)", "ועמדו", "שני", "האנשים", "בעדים", "הכתוב", "מדבר"]

abbrev witnesses4230 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 2 = ["מנהני", "מילי"]) ∧
    (witnesses4230 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["ועמדו", "שני", "האנשים", "בעדים", "הכתוב", "מדבר"]) ∧
    (witnesses4230 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoMenStand
