import VerifiedTalmud.Catalog
/-! 9:1:9. So. Only pure. -/
namespace Talmud.OnlyPureGather
open Catalog

def words : List String := ["כֵּן", "הִיא", "מַתְנִיתָה", "אִם", "כֵּן", "לֹא", "יִלְקְטוּ", "אֶלָּא", "טְהוֹרִים."]

abbrev pure4690 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["כֵּן", "הִיא", "מַתְנִיתָה"]) ∧
    (pure4690 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 6 = ["אִם", "כֵּן", "לֹא", "יִלְקְטוּ", "אֶלָּא", "טְהוֹרִים."]) ∧
    (pure4690 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnlyPureGather
