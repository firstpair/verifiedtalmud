import VerifiedTalmud.Catalog
/-! 3:4:1. The first location is the vessel removed from heat. Distinguish heating from taking off the chill, without supplying a numerical temperature. The hot-water prohibition expressly mentions the vessel. None leaves its application to the cup unsettled by this wording. -/
namespace Talmud.WarmingWaterInTheRemovedVessel
open Catalog

def words : List String := ["משנה:", "הַמֵּיחַם", "שֶׁפִּינָּהוּ", "לֹא", "יִתֵּן", "לְתוֹכוֹ", "מַיִם", "צוֹנִין", "בִּשְׁבִיל", "שֶׁיֵיחַמּוּ", "אֲבָל", "נוֹתֵן", "הוּא", "לְתוֹכוֹ", "וּלְתוֹךְ", "הַכּוֹס", "כְּדֵי", "לְהַפְשִׁירָן."]

inductive Aim1180 where
  | hot | lukewarm
  deriving DecidableEq
open Aim1180
def stated1180 (cup : Bool) : Aim1180 → Option Bool
  | hot => if cup then none else some false
  | lukewarm => some true

theorem textualCase (a : Aim1180) :
    ((words.drop 3).take 15 = ["לֹא", "יִתֵּן", "לְתוֹכוֹ", "מַיִם", "צוֹנִין", "בִּשְׁבִיל", "שֶׁיֵיחַמּוּ", "אֲבָל", "נוֹתֵן", "הוּא", "לְתוֹכוֹ", "וּלְתוֹךְ", "הַכּוֹס", "כְּדֵי", "לְהַפְשִׁירָן."]) ∧
    (stated1180 false a = some true ↔ a = lukewarm) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Aim1180) :
    ((words.drop 10).take 8 = ["אֲבָל", "נוֹתֵן", "הוּא", "לְתוֹכוֹ", "וּלְתוֹךְ", "הַכּוֹס", "כְּדֵי", "לְהַפְשִׁירָן."]) ∧
    (stated1180 true a = stated1180 false a ↔ a = lukewarm) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WarmingWaterInTheRemovedVessel
