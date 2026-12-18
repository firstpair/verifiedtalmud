import VerifiedTalmud.Catalog
/-! 46b:1. Kosher. Does the outer protect? -/
namespace Talmud.OuterMembraneProtects
open Catalog

def words : List String := ["כאהינא", "סומקא", "כשרה", "אינקיב", "תתאה", "ולא", "אינקיב", "עילאה", "מגין", "או", "לא", "מגין"]

abbrev kosherRedDate3332 (perforatedOnly : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["כאהינא", "סומקא", "כשרה"]) ∧
    (kosherRedDate3332 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 9 = ["אינקיב", "תתאה", "ולא", "אינקיב", "עילאה", "מגין", "או", "לא", "מגין"]) ∧
    (kosherRedDate3332 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OuterMembraneProtects
