import VerifiedTalmud.Catalog
/-! 7:7:1. The first reason concerns the occasion of human wrongdoing. The two coordinates record reasons offered without imputing moral fault to the animal. Even holding the past event fixed, the second reason depends on the prospect of public identification. -/
namespace Talmud.TwoReasonsWithoutAnimalCulpability
open Catalog

def words : List String := ["משנה:", "הַבָּא", "עַל", "הַזָּכָר", "וְעַל", "הַבְּהֵמָה", "וְהָאִשָׁה", "הַמְבִיאָה", "אֶת", "הַבְּהֵמָה.", "אִם", "אָדָם", "חָטָא", "בְּהֵמָה", "מָה", "חָטָאת.", "אֶלָּא", "לְפִי", "שֶׁבָּאת", "לָאָדָם", "תַּקָּלָה", "עַל", "יָדָהּ", "לְפִיכָךְ", "אָמַר", "הַכָּתוּב", "תִּיסָּקֵל.", "דָּבָר", "אַחֵר", "שֶׁלֹּא", "תְהֵא", "הַבְּהֵמָה", "עוֹבֶרֶת", "בַּשּׁוּק", "וְיֹאמְרוּ", "זוֹ", "הִיא", "שֶׁנִּסְקַל", "אִישׁ", "פְּלוֹנִי", "עַל", "יָדֶיהָ:"]

abbrev reasons417 (occasion recognition : Bool) := (occasion, recognition)

theorem textualCase (a : Bool) :
    ((words.drop 10).take 6 = ["אִם", "אָדָם", "חָטָא", "בְּהֵמָה", "מָה", "חָטָאת."] ∧
     (words.drop 17).take 6 = ["לְפִי", "שֶׁבָּאת", "לָאָדָם", "תַּקָּלָה", "עַל", "יָדָהּ"]) ∧
    ((reasons417 a true).1 = (reasons417 a false).1) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 27).take 8 = ["דָּבָר", "אַחֵר", "שֶׁלֹּא", "תְהֵא", "הַבְּהֵמָה", "עוֹבֶרֶת", "בַּשּׁוּק", "וְיֹאמְרוּ"]) ∧
    ((reasons417 a true).2 ≠ (reasons417 a false).2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoReasonsWithoutAnimalCulpability
