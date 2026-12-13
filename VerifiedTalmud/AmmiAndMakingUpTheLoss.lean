import VerifiedTalmud.Catalog
/-! 10b:15. Reading Rabbi Ammi’s exposition as a requirement to complete the value, the unique payment that restores the initial value is its shortfall over the carcass retained by the owner. For a fixed prior value, any increase in the retained value reduces the compensating payment by exactly the same amount. -/
namespace Talmud.AmmiAndMakingUpTheLoss
open Catalog

def words : List String := ["מנא", "הני", "מילי", "אמר", "ר'", "אמי", "דאמר", "קרא", "(ויקרא", "כד,", "יח)", "מכה", "נפש", "בהמה", "ישלמנה", "אל", "תקרי", "ישלמנה", "אלא", "ישלימנה"]

def shortfall (before remains : Nat) := before - remains

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 5).take 1 = ["אמי"]) else
  false

theorem textualCase (b r p : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 15).take 5 = ["אל", "תקרי", "ישלמנה", "אלא", "ישלימנה"]) ∧
    (r ≤ b → (r + p = b ↔ p = shortfall b r)) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall
  omega

theorem consequence (b x y : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 11).take 4 = ["מכה", "נפש", "בהמה", "ישלמנה"]) ∧
    (x ≤ y → y ≤ b → shortfall b x = shortfall b y + (y - x)) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall
  omega

end Talmud.AmmiAndMakingUpTheLoss
