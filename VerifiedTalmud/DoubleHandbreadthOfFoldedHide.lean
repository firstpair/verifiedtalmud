import VerifiedTalmud.Catalog
/-! 123a:15. One handbreadth folded double uses two handbreadths of hide. Width is measured in handbreadths. With two equal layers, exactly one handbreadth of width gives the stated two handbreadths before folding. -/
namespace Talmud.DoubleHandbreadthOfFoldedHide
open Catalog

def words : List String := ["אמר", "אביי", "טפח", "כפול", "תניא", "נמי", "הכי", "כמה", "כדי", "אחיזה", "טפח", "כפול"]

abbrev unfolded (width : Nat) := width + width
abbrev grasp : Nat := 1

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["אמר", "אביי", "טפח", "כפול"]) ∧
    (unfolded grasp = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 8 = ["תניא", "נמי", "הכי", "כמה", "כדי", "אחיזה", "טפח", "כפול"]) ∧
    (unfolded w = 2 ↔ w = grasp) := by
  refine ⟨by decide, ?_⟩
  unfold unfolded grasp; omega

end Talmud.DoubleHandbreadthOfFoldedHide
