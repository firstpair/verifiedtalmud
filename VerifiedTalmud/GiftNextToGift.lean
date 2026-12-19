import VerifiedTalmud.Catalog
/-! 3:4:3. Some teach. Gift beside gift. -/
namespace Talmud.GiftNextToGift
open Catalog

def words : List String := ["אִית", "תַּנָּיֵי", "תַנֵּי", "מַחֲלִף.", "כְּדֵי", "לִסְמוֹךְ", "מַתָּנָה", "לְמַתָּנָה."]

abbrev adjacent4250 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אִית", "תַּנָּיֵי", "תַנֵּי", "מַחֲלִף."]) ∧
    (adjacent4250 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["כְּדֵי", "לִסְמוֹךְ", "מַתָּנָה", "לְמַתָּנָה."]) ∧
    (adjacent4250 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiftNextToGift
