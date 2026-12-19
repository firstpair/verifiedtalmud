import VerifiedTalmud.Catalog
/-! 88a:1. Its people. Not stopping work. -/
namespace Talmud.TiberiasPeople
open Catalog

def words : List String := ["אנשי", "טבריא", "כמי", "שלא", "יבטל", "ממלאכתו", "דמי"]

abbrev likeWorker4197 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אנשי", "טבריא"]) ∧
    (likeWorker4197 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["כמי", "שלא", "יבטל", "ממלאכתו", "דמי"]) ∧
    (likeWorker4197 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TiberiasPeople
