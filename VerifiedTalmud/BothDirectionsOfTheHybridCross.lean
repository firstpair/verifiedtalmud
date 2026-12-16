import VerifiedTalmud.Catalog
/-! 80a:5. Goat sire with deer dam and deer sire with goat dam both supply examples. This identifies the disputed cases. In this two-species model membership in the examples is symmetric without deciding the underlying dispute. -/
namespace Talmud.BothDirectionsOfTheHybridCross
open Catalog

def words : List String := ["לענין", "אותו", "ואת", "בנו", "משכחת", "לה", "בין", "בתייש", "הבא", "על", "הצבייה", "ובין", "בצבי", "הבא", "על", "התיישה"]

abbrev crosses403 (goatSire goatDam : Bool) := goatSire != goatDam

theorem textualCase  :
    ((words.drop 6).take 10 = ["בין", "בתייש", "הבא", "על", "הצבייה", "ובין", "בצבי", "הבא", "על", "התיישה"]) ∧
    (crosses403 true false = true ∧ crosses403 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 0).take 6 = ["לענין", "אותו", "ואת", "בנו", "משכחת", "לה"]) ∧
    (crosses403 a b = crosses403 b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BothDirectionsOfTheHybridCross
