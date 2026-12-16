import VerifiedTalmud.Catalog
/-! 44b:1. Use common units for the width reading. Wall contribution and inner contribution together must exceed half the full width. Take an inner measure exactly half affected and a positive wall contribution entirely affected. The two abstract tests then diverge. -/
namespace Talmud.WallAndLumenMeasures
open Catalog

def words : List String := ["רוב", "עוביה", "ואמרי", "לה", "רוב", "חללה"]

abbrev majority576 (part total : Nat) := total < 2*part

theorem textualCase (i w n m : Nat) :
    ((words.drop 0).take 2 = ["רוב", "עוביה"]) ∧
    (majority576 (i+w) (n+m) ↔ n+m < 2*i+2*w) := by
  refine ⟨by decide, ?_⟩
  unfold majority576
  omega

theorem consequence (i w : Nat) :
    ((words.drop 2).take 4 = ["ואמרי", "לה", "רוב", "חללה"]) ∧
    (0 < w → majority576 (i+w) (2*i+w) ∧ ¬ majority576 i (2*i)) := by
  refine ⟨by decide, ?_⟩
  unfold majority576
  omega

end Talmud.WallAndLumenMeasures
