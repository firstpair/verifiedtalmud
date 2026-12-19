import VerifiedTalmud.Catalog
/-! 100b:1. Halitza and levirate. One each. -/
namespace Talmud.BrothersFromBothHusbands
open Catalog

def words : List String := ["היו", "לו", "אחים", "מן", "הראשון", "ואחים", "מן", "השני", "שלא", "מאותה", "האם", "הוא", "חולץ", "ומייבם", "והם", "אחד", "חולץ", "ואחד", "מייבם"]

abbrev halitza4706 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 3 = ["הוא", "חולץ", "ומייבם"]) ∧
    (halitza4706 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["והם", "אחד", "חולץ", "ואחד", "מייבם"]) ∧
    (halitza4706 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrothersFromBothHusbands
