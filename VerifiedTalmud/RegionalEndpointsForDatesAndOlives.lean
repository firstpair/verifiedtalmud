import VerifiedTalmud.Catalog
/-! 9:2:10. The flags record continuing availability. Compare the date rule across both possible states of the olive localities. Read disappearance from Meron and Gush Halav conjunctively. No corresponding locality is specified here for carobs. -/
namespace Talmud.RegionalEndpointsForDatesAndOlives
open Catalog

def words : List String := ["כָּל", "הָאֲרָצוֹת", "כְּאַחַת", "לַזֵּתִים", "וְלַתְּמָרִים.", "תַּנֵּי", "אַף", "לֶחָרוּבִין.", "תַּנֵּי", "אוֹכְלִין", "עַל", "הַתְּמָרִים", "עַד", "שֶׁיִּכְלוּ", "מִירִיחוֹ", "וְעַל", "הַזֵּיתִים", "עַד", "שֶׁיִּכְלוּ", "מִמֵּרוֹן", "וּמִגּוּשׁ", "חָלָב."]

abbrev available71 (dates jericho meron giscala : Bool) := if dates then jericho else meron || giscala

theorem textualCase (j m g : Bool) :
    ((words.drop 0).take 5 = ["כָּל", "הָאֲרָצוֹת", "כְּאַחַת", "לַזֵּתִים", "וְלַתְּמָרִים."] ∧
     (words.drop 9).take 6 = ["אוֹכְלִין", "עַל", "הַתְּמָרִים", "עַד", "שֶׁיִּכְלוּ", "מִירִיחוֹ"]) ∧
    (available71 true j m g = j ∧ available71 true j (!m) (!g) = j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases m <;> cases g <;> decide

theorem consequence (j m g : Bool) :
    ((words.drop 15).take 7 = ["וְעַל", "הַזֵּיתִים", "עַד", "שֶׁיִּכְלוּ", "מִמֵּרוֹן", "וּמִגּוּשׁ", "חָלָב."]) ∧
    (available71 false j m g = false ↔ m = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases m <;> cases g <;> decide

end Talmud.RegionalEndpointsForDatesAndOlives
