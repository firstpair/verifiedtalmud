import VerifiedTalmud.Catalog
/-! 6b:14. The flags mark that the garment is new and that it is frayed. Ravina compares a new woolen cloak with a frayed one: the two differ in shade. Plain Ravina is entered as ravina-(i) by the project convention. Same flags for a linen sheet. A sheet that is both new and frayed is no comparison; only a new against a frayed one is. -/
namespace Talmud.NewAndFrayedGarmentShades
open Catalog

def words : List String := ["רבינא", "אמר", "כגון", "גלימא", "דעמר", "ושחקיה", "סדינא", "דכיתנא", "ושחקיה:"]

abbrev distinctShade (newGarment frayed : Bool) : Bool := newGarment != frayed

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 1 = ["רבינא"]) else
  false

theorem textualCase (n f : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 3).take 3 = ["גלימא", "דעמר", "ושחקיה"]) ∧
    (distinctShade n f = true ↔ n ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 6).take 3 = ["סדינא", "דכיתנא", "ושחקיה:"]) ∧
    (distinctShade b b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.NewAndFrayedGarmentShades
