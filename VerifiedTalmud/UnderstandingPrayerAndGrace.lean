import VerifiedTalmud.Catalog
/-! 7:1:6. The clauses following prayer and grace begin with the same three-word formula. Prayer concerns articulating needs. Grace concerns knowing whom one blesses. -/
namespace Talmud.UnderstandingPrayerAndGrace
open Catalog

def words : List String := ["וּתְפִילָּה.", "כְּדֵי", "שֶׁיְּהֵא", "יוֹדֵעַ", "לִתְבוֹעַ", "צְרָכָיו.", "וּבִרְכַּת", "הַמָּזוֹן.", "כְּדֵי", "שֶׁיְּהֵא", "יוֹדֵעַ", "לְמִי", "מְבָרֵךְ."]

abbrev reason71 (start : Nat) := (words.drop start).take 5

theorem textualCase  :
    ((words.drop 0).take 6 = ["וּתְפִילָּה.", "כְּדֵי", "שֶׁיְּהֵא", "יוֹדֵעַ", "לִתְבוֹעַ", "צְרָכָיו."] ∧
     (words.drop 6).take 7 = ["וּבִרְכַּת", "הַמָּזוֹן.", "כְּדֵי", "שֶׁיְּהֵא", "יוֹדֵעַ", "לְמִי", "מְבָרֵךְ."]) ∧
    ((reason71 1).take 3 = (reason71 8).take 3 ∧ (reason71 1).take 3 = ["כְּדֵי","שֶׁיְּהֵא","יוֹדֵעַ"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["לִתְבוֹעַ", "צְרָכָיו."] ∧
     (words.drop 11).take 2 = ["לְמִי", "מְבָרֵךְ."]) ∧
    ((reason71 1).drop 3 = ["לִתְבוֹעַ","צְרָכָיו."] ∧ (reason71 8).drop 3 = ["לְמִי","מְבָרֵךְ."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnderstandingPrayerAndGrace
