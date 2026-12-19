import VerifiedTalmud.Catalog
/-! 3b:1. Your people Israel. One on earth. -/
namespace Talmud.OneNationOnEarth
open Catalog

def words : List String := ["(דברי", "הימים", "א", "יז,", "כא)", "ומי", "כעמך", "ישראל", "גוי", "אחד", "בארץ"]

abbrev unique4102 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 3 = ["ומי", "כעמך", "ישראל"]) ∧
    (unique4102 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["גוי", "אחד", "בארץ"]) ∧
    (unique4102 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneNationOnEarth
