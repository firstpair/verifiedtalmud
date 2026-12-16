import VerifiedTalmud.Catalog
/-! 5:1:7. Compare only over either stone and in the intervening space. Without a ploughed strip the latter alone is impure. Treating the markers as isolated clears the interval. The explicitly impure surroundings are a third location outside this comparison. -/
namespace Talmud.PloughedGroundBetweenMarkedStones
open Catalog

def words : List String := ["תַּנֵּי", "מָצָא", "אֶבֶן", "אַחַת", "מְצוּיֶינֶת", "אַף", "עַל", "פִּי", "שֶׁאֵין", "מְקַיְימִין", "כֵּן", "הַמַּאֲהִיל", "עָלֶיהָ", "טָהוֹר.", "אֲנִי", "אוֹמֵר", "מֵת", "קַמְצוֹץ", "הָיָה", "נָתוּן", "תַּחְתֶּיהָ.", "הָיוּ", "שְׁתַּיִם", "הַמַּאֲהִיל", "עֲלֵיהֶן", "טָהוֹר", "וּבֵינֵיהֶן", "טָמֵא.", "הָיָה", "חָרוּשׁ", "בֵּנְתָיִים", "הֲרֵי", "הֵן", "כִּיחִידִיּוֹת", "בֵּינֵיהֶן", "טָהוֹר", "וּסְבִיבוֹתָן", "טָמֵא."]

abbrev impure390 (between ploughed : Bool) := between && !ploughed

theorem textualCase (b : Bool) :
    ((words.drop 21).take 7 = ["הָיוּ", "שְׁתַּיִם", "הַמַּאֲהִיל", "עֲלֵיהֶן", "טָהוֹר", "וּבֵינֵיהֶן", "טָמֵא."]) ∧
    (impure390 b false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 28).take 10 = ["הָיָה", "חָרוּשׁ", "בֵּנְתָיִים", "הֲרֵי", "הֵן", "כִּיחִידִיּוֹת", "בֵּינֵיהֶן", "טָהוֹר", "וּסְבִיבוֹתָן", "טָמֵא."]) ∧
    (impure390 b false ≠ impure390 b true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PloughedGroundBetweenMarkedStones
