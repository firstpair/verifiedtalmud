import VerifiedTalmud.Catalog
/-! 4:1:5. She is released too. He is not. -/
namespace Talmud.MeAlsoNazir
open Catalog

def words : List String := ["הֲרֵינִי", "נָזִיר", "וְאַתּ", "כול׳.", "הוּתָּר", "הוּא", "הִיא", "הוּתְּרָה.", "הוּתְּרָה", "הִיא", "הוּא", "לֹא", "הוּתָּר."]

abbrev released2620 (released : String) (who : String) : Bool := released == who || released == "him"

theorem textualCase  :
    ((words.drop 0).take 8 = ["הֲרֵינִי", "נָזִיר", "וְאַתּ", "כול׳.", "הוּתָּר", "הוּא", "הִיא", "הוּתְּרָה."]) ∧
    (released2620 "him" "her" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["הוּתְּרָה", "הִיא", "הוּא", "לֹא", "הוּתָּר."]) ∧
    (released2620 "her" "him" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeAlsoNazir
