import VerifiedTalmud.Catalog
/-! 42a:5. The flag says whether one holds it may be slaughtered for an individual. Not for an individual. -/
namespace Talmud.NoPaschalForAnIndividual
open Catalog

def words : List String := ["ואכתי", "מיבעי", "ליה", "דשוחטין", "את", "הפסח", "על", "היחיד", "סבר", "לה", "כמ\"ד", "אין", "שוחטין", "את", "הפסח", "על", "היחיד"]

abbrev forIndividual3353 (view : Bool) : Bool := view

theorem textualCase  :
    ((words.drop 0).take 8 = ["ואכתי", "מיבעי", "ליה", "דשוחטין", "את", "הפסח", "על", "היחיד"]) ∧
    (forIndividual3353 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 9 = ["סבר", "לה", "כמ\"ד", "אין", "שוחטין", "את", "הפסח", "על", "היחיד"]) ∧
    (forIndividual3353 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoPaschalForAnIndividual
