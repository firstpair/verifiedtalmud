import VerifiedTalmud.Catalog
/-! 1:1:15. Track ritual impurity at the individual markers and in the interval, in that order. The ploughed case uses the single-marker reading for the surroundings. Reversing the condition exchanges the two classifications without changing the number of markers. -/
namespace Talmud.TwoMarkedStonesAndAPloughedStrip
open Catalog

def words : List String := ["וּמָצָא", "אֶבֶן", "אַחַת", "מְצוּיֶינֶת.", "אַף", "עַל", "פִּי", "שֶׁאֵין", "מְקַיְימִין", "כֵּן", "הַמַּאֲהִיל", "עָלֶיהָ", "טָמֵא.", "אֲנִי", "אוֹמֵר.", "מֵת", "מְצוּיָין", "וְהָיָה", "נָתוּן", "תַּחְתֶּיהָ.", "הָיוּ", "שְׁתַיִם.", "הַמַּאֲהִיל", "עָלֶיהֶן", "טהוֹר", "וּבֵינֵיהֶן", "טָמֵא.", "אִם", "הָיָה", "חוֹרֶשׁ", "בֵּנְתַּיִים", "הֲרֵי", "הֵן", "כִּיחִידִיּוֹת.", "בֵּינֵיהֶן", "טָהוֹר", "וּסְבִיבוֹתֵיהֶן", "טָמֵא."]

abbrev zones1190 (ploughed : Bool) := (ploughed,!ploughed)

theorem textualCase (p : Bool) :
    ((words.drop 20).take 7 = ["הָיוּ", "שְׁתַיִם.", "הַמַּאֲהִיל", "עָלֶיהֶן", "טהוֹר", "וּבֵינֵיהֶן", "טָמֵא."] ∧
     (words.drop 27).take 11 = ["אִם", "הָיָה", "חוֹרֶשׁ", "בֵּנְתַּיִים", "הֲרֵי", "הֵן", "כִּיחִידִיּוֹת.", "בֵּינֵיהֶן", "טָהוֹר", "וּסְבִיבוֹתֵיהֶן", "טָמֵא."]) ∧
    ((zones1190 p).1 ≠ (zones1190 p).2) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 27).take 11 = ["אִם", "הָיָה", "חוֹרֶשׁ", "בֵּנְתַּיִים", "הֲרֵי", "הֵן", "כִּיחִידִיּוֹת.", "בֵּינֵיהֶן", "טָהוֹר", "וּסְבִיבוֹתֵיהֶן", "טָמֵא."]) ∧
    (zones1190 (!p) = ((zones1190 p).2,(zones1190 p).1)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoMarkedStonesAndAPloughedStrip
