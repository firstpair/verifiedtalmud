import VerifiedTalmud.Catalog
/-! 64b:5–6. Use the baraita cited for Abaye’s retraction, with an initial daughter and one subsequent qualifying miscarriage. Count from the initial birth, using the eighty days specified in the aligned explanation. -/
namespace Talmud.BoundaryForAnotherBirthOffering
open Catalog

def paragraph5 : List String := ["ואף", "אביי", "הדר", "ביה", "דתניא"]
def paragraph6 : List String := ["יום", "מלאת", "תביא", "תוך", "מלאת", "לא", "תביא"]

def words : List String := paragraph5 ++ paragraph6
abbrev offerings (day : Nat) : Nat := if day ≤ 80 then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["ואף", "אביי", "הדר", "ביה", "דתניא"] ∧
     (words.drop 5).take 7 = ["יום", "מלאת", "תביא", "תוך", "מלאת", "לא", "תביא"]) ∧
    (offerings 81 = offerings 80 + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 7 = ["יום", "מלאת", "תביא", "תוך", "מלאת", "לא", "תביא"]) ∧
    (offerings d ≠ offerings (d+1) ↔ d = 80) := by
  refine ⟨by decide, ?_⟩
  unfold offerings; split <;> split <;> omega

end Talmud.BoundaryForAnotherBirthOffering
