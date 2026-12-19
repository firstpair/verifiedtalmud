import VerifiedTalmud.Catalog
/-! 104b:1. Use half-kav units for Rav Naḥman’s seven and a half kav per kor. In this formulation the area of nine kav must remain after deduction. Translating both plot and overage by one kor and its allowance preserves the test. Check the half-unit just below and the boundary itself. This tests the nine-kav condition for return of land, leaving any monetary adjustment below it open. -/
namespace Talmud.AllowancePerKorAndTheRemainder
open Catalog

def words : List String := ["ואי", "איכא", "מילתא", "יתירא", "(דהוי)", "לתשעת", "קבין", "הדרי"]

def context104ap10 : List String := ["ורב", "נחמן", "אמר", "נותן", "שבעת", "קבין", "ומחצה", "לכל", "כור", "וכור"]
def nineBeyond (kor surplus : Nat) := 18 ≤ surplus - 15 * kor
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context104ap10.drop 0).take 10 = ["ורב", "נחמן", "אמר", "נותן", "שבעת", "קבין", "ומחצה", "לכל", "כור", "וכור"]) else
  false

theorem textualCase (k s : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 4 = ["ואי", "איכא", "מילתא", "יתירא"]) ∧
    (nineBeyond (k + 1) (s + 15) ↔ nineBeyond k s) := by
  refine ⟨by decide, ?_⟩
  unfold nineBeyond; omega

theorem consequence (k : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 3 = ["לתשעת", "קבין", "הדרי"]) ∧
    (¬ nineBeyond k (15*k+17) ∧ nineBeyond k (15*k+18)) := by
  refine ⟨by decide, ?_⟩
  unfold nineBeyond; omega

end Talmud.AllowancePerKorAndTheRemainder
