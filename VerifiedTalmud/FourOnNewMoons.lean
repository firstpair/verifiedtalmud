import VerifiedTalmud.Catalog
/-! 4:2:1. Four read. Neither. -/
namespace Talmud.FourOnNewMoons
open Catalog

def words : List String := ["משנה:", "וּבְרָאשֵׁי", "חֳדָשִׁים", "וּבְחוֹלוֹ", "שֶׁל", "מוֹעֵד", "קוֹרִין", "אַרְבָּעָה.", "אֵין", "פּוֹחֲתִין", "מֵהֶן", "וְאֵין", "מוֹסִיפִין", "עֲלֵיהֶן", "וְאֵין", "מַפְטִירִין", "בַּנָּבִיא.", "הַפּוֹתֵחַ", "וְהַחוֹתֵם", "בַּתּוֹרָה", "מְבָרֵךְ", "לְפָנֶיהָ", "וּלְאַחֲרֶיהָ."]

abbrev readers3902 : Nat := 4

theorem textualCase  :
    ((words.drop 1).take 7 = ["וּבְרָאשֵׁי", "חֳדָשִׁים", "וּבְחוֹלוֹ", "שֶׁל", "מוֹעֵד", "קוֹרִין", "אַרְבָּעָה."]) ∧
    (readers3902 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["אֵין", "פּוֹחֲתִין", "מֵהֶן", "וְאֵין", "מוֹסִיפִין", "עֲלֵיהֶן"]) ∧
    (readers3902 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourOnNewMoons
