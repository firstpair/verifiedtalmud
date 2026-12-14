import VerifiedTalmud.Catalog
/-! 1:1:6. The flags say the light is the sun’s or the moon’s or a star’s. Every such light is excluded; only a candle is valid. The first flag says the search is by candlelight; the second that it is daytime. Since the baraita mentions the sun it implies that even by day only a candle is valid. -/
namespace Talmud.SearchingByCandlelightByDay
open Catalog

def words : List String := ["וְצָרִיךְ", "לִבְדּוֹק", "לָאוֹר", "הַנֵּר.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "אֵין", "בּוֹדְקִין", "לֹא", "לְאוֹר", "הַחַמָּה", "וְלֹא", "לְאוֹר", "הַלְּבָנָה", "וְלֹא", "לְאוֹר", "הַכּוֹכָבִים", "אֶלָּא", "לְאוֹר", "הַנֵּר.", "נִיחָא", "לֹא", "לְאוֹר", "הַלְּבָנָה", "וְלֹא", "לְאוֹר", "הַכּוֹכָבִים", "(וְלֹא)", "[אֶלָּא]", "לְאוֹר", "חַמָּה.", "וְכִי", "יֵשׁ", "חַמָּה", "בַלַּיְלָה.", "הָדָא", "אָמְרַה.", "אֲפִילוּ", "בַיּוֹם", "צָרִיךְ", "לִבְדּוֹק", "לְאוֹר", "הַנֵּר.", "לֹא", "סוֹף", "דָּבָר", "בַּיִת", "שֶׁאֵין", "בּוֹ", "אוֹרָה.", "אֶלָּא", "אֲפִילוּ", "בַּיִת", "שֶׁיֵּשׁ", "בּוֹ", "אוֹרָה", "אֲפִילו", "בְיוֹם", "צָרִיךְ", "לִבְדּוֹק", "לְאוֹר", "הַנֵּר."]

abbrev validSearch (byCandle daytime : Bool) : Bool := byCandle
abbrev lightExcluded (isSun isMoonOrStar : Bool) : Bool := isSun || isMoonOrStar

theorem textualCase (s m : Bool) :
    ((words.drop 7).take 11 = ["אֵין", "בּוֹדְקִין", "לֹא", "לְאוֹר", "הַחַמָּה", "וְלֹא", "לְאוֹר", "הַלְּבָנָה", "וְלֹא", "לְאוֹר", "הַכּוֹכָבִים"]) ∧
    (lightExcluded s m = false ↔ s = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence (c : Bool) :
    ((words.drop 38).take 6 = ["אֲפִילוּ", "בַיּוֹם", "צָרִיךְ", "לִבְדּוֹק", "לְאוֹר", "הַנֵּר."]) ∧
    (validSearch c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SearchingByCandlelightByDay
