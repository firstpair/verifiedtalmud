import VerifiedTalmud.Catalog
/-! 13:3:1. The flag says whether he spoils to repair. Like repairing. -/
namespace Talmud.SpoilersAreExempt
open Catalog

def words : List String := ["משנה:", "הַקּוֹרֵעַ", "בַּחֲמָתוֹ", "וְעַל", "מֵתוֹ", "כָּל", "הַמְקַלְקְלִין", "פְּטוּרִין.", "וְהַמְקַלְקֵל", "עַל", "מְנָת", "לְתַקֵּן", "שִׁיעוּרוֹ", "כִּמְתַקֵּן:"]

abbrev liable3145 (toRepair : Bool) : Bool := toRepair

theorem textualCase  :
    ((words.drop 1).take 7 = ["הַקּוֹרֵעַ", "בַּחֲמָתוֹ", "וְעַל", "מֵתוֹ", "כָּל", "הַמְקַלְקְלִין", "פְּטוּרִין."]) ∧
    (liable3145 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["וְהַמְקַלְקֵל", "עַל", "מְנָת", "לְתַקֵּן", "שִׁיעוּרוֹ", "כִּמְתַקֵּן:"]) ∧
    (liable3145 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpoilersAreExempt
