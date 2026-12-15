import VerifiedTalmud.Catalog
/-! 40a:8–9. Assume testing identifies genuine tekhelet. Prior use for sampling remains an independent disqualification. Model the objection that correspondence alone does not establish compliance. Rava’s reply begins here and is left open. -/
namespace Talmud.TestingTheDyeAndItsHistory
open Catalog

def paragraph8 : List String := ["וליבדקוה", "אלא", "גזירה", "משום", "טעימה"]
def paragraph9 : List String := ["וליכתבה", "אדיסקי", "אדיסקי", "ליקום", "וליסמוך", "אמר", "רבא", "השתא"]

def words : List String := paragraph8 ++ paragraph9
abbrev suitable (genuine sampled : Bool) := genuine && !sampled

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 1 = ["רבא"]) else
  false

theorem textualCase (g s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["וליבדקוה", "אלא", "גזירה", "משום", "טעימה"]) ∧
    (suitable g s ≠ g ↔ g = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 5).take 8 = ["וליכתבה", "אדיסקי", "אדיסקי", "ליקום", "וליסמוך", "אמר", "רבא", "השתא"]) ∧
    (∃ sampled : Bool, suitable true sampled = false ∧ suitable true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TestingTheDyeAndItsHistory
