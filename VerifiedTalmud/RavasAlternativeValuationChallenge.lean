import VerifiedTalmud.Catalog
/-! 41b:10. Under the proposed exhaustive two-category assumption each option has a valuation. The numbers are illustrative positive amounts, not statutory rates. The question does not decide which category applies. If both alternatives carry positive amounts, even the lesser is positive. This models a consequence of the premise Rava tests. -/
namespace Talmud.RavasAlternativeValuationChallenge
open Catalog

def words : List String := ["א\"ל", "רבא", "אלא", "מעתה", "בערכין", "יערך"]

inductive Category where | male | female deriving DecidableEq
abbrev value (maleValue femaleValue : Nat) : Category → Nat | .male => maleValue | .female => femaleValue

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["אלא", "מעתה", "בערכין", "יערך"]) ∧
    (value 2 3 .male > 0 ∧ value 2 3 .female > 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m f : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 5 = ["רבא", "אלא", "מעתה", "בערכין", "יערך"]) ∧
    (0 < m → 0 < f → 0 < min (value m f .male) (value m f .female)) := by
  refine ⟨by decide, ?_⟩
  simp [value] <;> omega

end Talmud.RavasAlternativeValuationChallenge
