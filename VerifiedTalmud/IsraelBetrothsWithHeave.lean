import VerifiedTalmud.Catalog
/-! 2:9:1. The flag says whether he is an Israel. Yes. -/
namespace Talmud.IsraelBetrothsWithHeave
open Catalog

def words : List String := ["משנה:", "הַמְקַדֵּשׁ", "בִּתְרוּמוֹת", "וּבְמַעְשְׂרוֹת", "וּבְמַתְּנוֹת", "כְּהוּנָּה", "וּבִדְמֵי", "חַטָּאת", "וּבְאֵפֶר", "חַטָּאת", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת", "וַאֲפִילוּ", "יִשְׂרָאֵל."]

abbrev betrothed3140 (israel : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["הַמְקַדֵּשׁ", "בִּתְרוּמוֹת", "וּבְמַעְשְׂרוֹת", "וּבְמַתְּנוֹת", "כְּהוּנָּה"]) ∧
    (betrothed3140 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת", "וַאֲפִילוּ", "יִשְׂרָאֵל."]) ∧
    (betrothed3140 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IsraelBetrothsWithHeave
