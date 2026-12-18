import VerifiedTalmud.Catalog
/-! 1:2:1. The flag says whether one follows Beit Hillel. It is not heave. -/
namespace Talmud.OlivesForOil
open Catalog

def words : List String := ["משנה:", "אֵין", "תּוֹרְמִין", "זֵתִים", "עַל", "הַשֶּׁמֶן", "וְלֹא", "עֲנָבִים", "עַל", "הַיַּיִן", "וְאִם", "תָּרְמוּ", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "תְּרוּמַת", "עַצְמָן", "בָּהֶן.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "אֵין", "תְּרוּמָתוֹ", "תְרוּמָה."]

abbrev valid2827 (hillel : Bool) : Bool := !hillel

theorem textualCase  :
    ((words.drop 1).take 9 = ["אֵין", "תּוֹרְמִין", "זֵתִים", "עַל", "הַשֶּׁמֶן", "וְלֹא", "עֲנָבִים", "עַל", "הַיַּיִן"]) ∧
    (valid2827 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 6 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים", "אֵין", "תְּרוּמָתוֹ", "תְרוּמָה."]) ∧
    (valid2827 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OlivesForOil
