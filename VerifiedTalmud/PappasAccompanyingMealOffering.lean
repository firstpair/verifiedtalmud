import VerifiedTalmud.Catalog
/-! 15b:10. Rav Pappa identifies the libation accompaniment. Assume no qualifying animal material remains, whatever amount of meal remains. Hold eligible animal portions and the required amount fixed. This isolates the exclusion of the meal offering without choosing a minimum. -/
namespace Talmud.PappasAccompanyingMealOffering
open Catalog

def words : List String := ["מנחה", "מאי", "עבידתיה", "אמר", "רב", "פפא", "מנחת", "נסכים:"]

abbrev animalRemnant (meat fat : Nat) := meat + fat
abbrev sufficient (meat fat _meal required : Nat) := required ≤ animalRemnant meat fat

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 4).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (m r : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 5 = ["אמר", "רב", "פפא", "מנחת", "נסכים:"]) ∧
    (0 < r → ¬ sufficient 0 0 m r) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient animalRemnant
  omega

theorem consequence (a b x y r : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["מנחה", "מאי", "עבידתיה"] ∧
     (words.drop 6).take 2 = ["מנחת", "נסכים:"]) ∧
    (sufficient a b x r ↔ sufficient a b y r) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.PappasAccompanyingMealOffering
