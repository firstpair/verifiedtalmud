import VerifiedTalmud.Catalog
/-! 16a:1. At a common numerical threshold in suitable units, add pieces of the two species classes for impurity. For eating test each class separately. The maximum records whether either class suffices. Levi combines the two classes also for eating. Relative to the larger class alone the increase equals the smaller class, including zero. -/
namespace Talmud.MixedCarcassesAndThresholds
open Catalog

def words : List String := ["לא", "שנו", "אלא", "לענין", "טומאה", "אבל", "לענין", "אכילה", "טהורין", "בפני", "עצמן", "וטמאים", "בפני", "עצמן", "ולוי", "אמר", "אפילו", "לאכילה", "נמי", "מצטרפין"]

def context15bp15 : List String := ["גמ׳", "אמר", "רב"]
def context16ap1 : List String := ["לא", "שנו", "אלא", "לענין", "טומאה", "אבל", "לענין", "אכילה", "טהורין", "בפני", "עצמן", "וטמאים", "בפני", "עצמן", "ולוי", "אמר", "אפילו", "לאכילה", "נמי", "מצטרפין"]
def counted (levi eating : Bool) (a b : Nat) :=
  if eating && !levi then max a b else a + b
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context15bp15.drop 1).take 2 = ["אמר", "רב"]) else
  if p = «levi-b-sisi» then decide ((context16ap1.drop 14).take 1 = ["ולוי"]) else
  false

theorem textualCase (a b t : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 14 = ["לא", "שנו", "אלא", "לענין", "טומאה", "אבל", "לענין", "אכילה", "טהורין", "בפני", "עצמן", "וטמאים", "בפני", "עצמן"]) ∧
    ((counted false false a b ≥ t ∧ counted false true a b < t) ↔ a < t ∧ b < t ∧ t ≤ a+b) := by
  refine ⟨by decide, ?_⟩
  simp [counted]; omega

theorem consequence (a b : Nat) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 6 = ["ולוי", "אמר", "אפילו", "לאכילה", "נמי", "מצטרפין"]) ∧
    (counted true true a b = counted false true a b + min a b) := by
  refine ⟨by decide, ?_⟩
  simp [counted]; omega

end Talmud.MixedCarcassesAndThresholds
