import VerifiedTalmud.Catalog
/-! 2:1:1. Apply the stated exception only to rice, keeping the other four listed products under the initial general rule. The phrase everywhere concerns the general obligation. The origin of the rice supplies the specific exception. -/
namespace Talmud.RiceOriginAndTheDemayList
open Catalog

def words : List String := ["משנה:", "אֵלּוּ", "דְּבָרִים", "מִתְעַשְּׂרִין", "דְּמַאי", "בְּכָל", "מָקוֹם.", "הַדְּבֵילָה", "וְהַתְּמָרִים", "וְהֶחָרוּבִין", "הָאוֹרֶז", "וְהַכַּמּוֹן.", "הָאוֹרֶז", "שֶׁבְּחוּצָה", "לָאָרֶץ", "כָּל", "הַמִּשְׁתַּמֵּשׁ", "מִמֶּנּוּ", "פָטוּר."]

abbrev tithed70 (rice imported : Bool) := !(rice && imported)

theorem textualCase (r : Bool) :
    ((words.drop 7).take 5 = ["הַדְּבֵילָה", "וְהַתְּמָרִים", "וְהֶחָרוּבִין", "הָאוֹרֶז", "וְהַכַּמּוֹן."] ∧
     (words.drop 12).take 7 = ["הָאוֹרֶז", "שֶׁבְּחוּצָה", "לָאָרֶץ", "כָּל", "הַמִּשְׁתַּמֵּשׁ", "מִמֶּנּוּ", "פָטוּר."]) ∧
    ((tithed70 r false ≠ tithed70 r true) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r i : Bool) :
    ((words.drop 1).take 6 = ["אֵלּוּ", "דְּבָרִים", "מִתְעַשְּׂרִין", "דְּמַאי", "בְּכָל", "מָקוֹם."] ∧
     (words.drop 12).take 7 = ["הָאוֹרֶז", "שֶׁבְּחוּצָה", "לָאָרֶץ", "כָּל", "הַמִּשְׁתַּמֵּשׁ", "מִמֶּנּוּ", "פָטוּר."]) ∧
    (tithed70 r i = false ↔ r = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

end Talmud.RiceOriginAndTheDemayList
