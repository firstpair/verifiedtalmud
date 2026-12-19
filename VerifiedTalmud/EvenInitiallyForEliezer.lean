import VerifiedTalmud.Catalog
/-! 103a:1. Asked. Even initially. -/
namespace Talmud.EvenInitiallyForEliezer
open Catalog

def words : List String := ["אי", "אליבא", "דר'", "אליעזר", "קאמר", "אפי'", "לכתחילה", "נמי"]

abbrev initially3860 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["דר'", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 5 = ["אי", "אליבא", "דר'", "אליעזר", "קאמר"]) ∧
    (initially3860 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 3 = ["אפי'", "לכתחילה", "נמי"]) ∧
    (initially3860 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenInitiallyForEliezer
