import VerifiedTalmud.Catalog
/-! 4:13:1. Lives and is fed. Court condition. -/
namespace Talmud.WidowLivesInHisHouse
open Catalog

def words : List String := ["משנה:", "וְאַתְּ", "תְּהֵא", "יָתְבָא", "בְּבֵיתִי", "וּמִתְזַנָּה", "מִנִּיכְסַיי", "כָּל", "יְמֵי", "מֵייגַּד", "אַרְמְלוּתִיךְ", "בְּבֵיתִי", "חַיָיב", "שֶׁהוּא", "תְנַיי", "בֵּית", "דִּין."]

abbrev condition4554 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["וְאַתְּ", "תְּהֵא", "יָתְבָא", "בְּבֵיתִי", "וּמִתְזַנָּה", "מִנִּיכְסַיי"]) ∧
    (condition4554 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["חַיָיב", "שֶׁהוּא", "תְנַיי", "בֵּית", "דִּין."]) ∧
    (condition4554 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WidowLivesInHisHouse
