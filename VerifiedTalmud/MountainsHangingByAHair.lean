import VerifiedTalmud.Catalog
/-! 10a:17. The flags say whether there are few verses and many laws. Many laws hang on scant verses. -/
namespace Talmud.MountainsHangingByAHair
open Catalog

def words : List String := ["מאי", "כהררין", "התלויין", "בשערה"]

abbrev hanging2502 (fewVerses manyLaws : Bool) : Bool := fewVerses && manyLaws

theorem textualCase  :
    ((words.drop 0).take 2 = ["מאי", "כהררין"]) ∧
    (hanging2502 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["התלויין", "בשערה"]) ∧
    (hanging2502 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MountainsHangingByAHair
