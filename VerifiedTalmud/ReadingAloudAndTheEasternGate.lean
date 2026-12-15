import VerifiedTalmud.Catalog
/-! 1:3:1. Model forgetting after learning and never having learned. These are possible reasons for the exercise, not conditions limiting the instruction. Preserve the three Hebrew terms for the morning demonstration. The stated aim is familiarity with the service. -/
namespace Talmud.ReadingAloudAndTheEasternGate
open Catalog

def words : List String := ["משנה:", "מָסְרוּ", "לוֹ", "זְקֵנִים", "מִזִּקְנֵי", "בֵּית", "דִּין", "קוֹרִין", "לְפָנָיו", "בְּסֵדֶר", "הַיּוֹם", "וְאוֹמְרִים", "לוֹ", "אִישִׁי", "כֹּהֵן", "גָּדוֹל", "קְרָא", "אַתָּה", "בְּפִיךָ", "שֶׁמָּא", "שָׁכַחְתָּ", "אוֹ", "שֶׁמָּא", "לֹא", "לָמַדְתָּ.", "עֶרֶב", "יוֹם", "הַכִּפּוּרִים", "שַׁחֲרִית", "מַעֲמִידִין", "אוֹתוֹ", "בְּשַׁעַר", "הַמִּזְרָח", "וּמַעֲבִירִין", "לְפָנָיו", "פָּרִים", "וְאֵילִים", "וּכְבָשִׂים", "כְּדֵי", "שֶׁיְּהֵא", "מַכִּיר", "וְרָגִיל", "בָּעֲבוֹדָה:"]

abbrev review (learned retained : Bool) := !learned || (learned && !retained)
abbrev animals := (words.drop 35).take 3

theorem textualCase (l r : Bool) :
    ((words.drop 16).take 9 = ["קְרָא", "אַתָּה", "בְּפִיךָ", "שֶׁמָּא", "שָׁכַחְתָּ", "אוֹ", "שֶׁמָּא", "לֹא", "לָמַדְתָּ."]) ∧
    (review l r = false ↔ l = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

theorem consequence  :
    ((words.drop 31).take 2 = ["בְּשַׁעַר", "הַמִּזְרָח"] ∧
     (words.drop 35).take 3 = ["פָּרִים", "וְאֵילִים", "וּכְבָשִׂים"] ∧
     (words.drop 38).take 5 = ["כְּדֵי", "שֶׁיְּהֵא", "מַכִּיר", "וְרָגִיל", "בָּעֲבוֹדָה:"]) ∧
    (animals.length = 3 ∧ animals.Nodup ∧ animals = ["פָּרִים","וְאֵילִים","וּכְבָשִׂים"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReadingAloudAndTheEasternGate
