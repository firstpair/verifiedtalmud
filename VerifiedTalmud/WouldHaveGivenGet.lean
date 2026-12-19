import VerifiedTalmud.Catalog
/-! 27b:1. Dies. Gives get. -/
namespace Talmud.WouldHaveGivenGet
open Catalog

def words : List String := ["דאי", "הוה", "ידע", "דמית", "מן", "לאלתר", "הוה", "גמר", "ויהיב", "גיטא"]

abbrev gives5623 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["דאי", "הוה", "ידע", "דמית"]) ∧
    (gives5623 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 6 = ["מן", "לאלתר", "הוה", "גמר", "ויהיב", "גיטא"]) ∧
    (gives5623 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WouldHaveGivenGet
