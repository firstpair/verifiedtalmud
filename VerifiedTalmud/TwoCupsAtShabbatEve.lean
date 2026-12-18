import VerifiedTalmud.Catalog
/-! 102b:1. Grace; two cups. The Gemara asks. -/
namespace Talmud.TwoCupsAtShabbatEve
open Catalog

def words : List String := ["גמרו", "כוס", "ראשון", "מברך", "עליו", "ברכת", "המזון", "והשני", "אומר", "עליו", "קדושת", "היום", "אמאי", "ונימרינהו", "לתרוייהו", "אחדא", "כסא"]

abbrev cups3444 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 7 = ["גמרו", "כוס", "ראשון", "מברך", "עליו", "ברכת", "המזון"]) ∧
    (cups3444 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["ונימרינהו", "לתרוייהו", "אחדא", "כסא"]) ∧
    (cups3444 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoCupsAtShabbatEve
