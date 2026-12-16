import VerifiedTalmud.Catalog
/-! 3:1:1. The first component records the obligation of Shema. Need for the bier decides it across the listed positions. The second component records prayer. Both groups are exempt from prayer, so only the unneeded group has unequal obligations. -/
namespace Talmud.ThoseNeededByTheBier
open Catalog

def words : List String := ["משנה:", "מִי", "שֶׁמֵּתוֹ", "מוּטָּל", "לְפָנָיו", "פָּטוּר", "מִקִּרְיַת", "שְׁמַע", "וּמִן", "הַתְּפִילִּין.", "נוֹשְׂאֵי", "הַמִּיטָּה", "וְחִילּוּפֵיהֶן", "וְחִילּוּפֵי", "חִילּוּפֵיהֶן", "אֶת", "שֶׁלִּפְנֵי", "הַמִּיטָּה", "וְאֶת", "שֶׁלְּאַחַר", "הַמִּיטָּה.", "אֶת", "שֶׁהַמִּיטָּה", "צוֹרֶךְ", "בָּהֶן", "פְּטוּרִין.", "וְאֶת", "שֶׁאֵין", "הַמִּיטָּה", "צוֹרֶךְ", "בָּהֶן", "חַיָיבִין.", "אֵילּוּ", "וָאֵילּוּ", "פְטוּרִין", "מִן", "הַתְּפִילָּה."]

abbrev obligations361 (needed : Bool) := (!needed, false)

theorem textualCase (n : Bool) :
    ((words.drop 21).take 11 = ["אֶת", "שֶׁהַמִּיטָּה", "צוֹרֶךְ", "בָּהֶן", "פְּטוּרִין.", "וְאֶת", "שֶׁאֵין", "הַמִּיטָּה", "צוֹרֶךְ", "בָּהֶן", "חַיָיבִין."]) ∧
    ((obligations361 n).1 = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    ((words.drop 32).take 5 = ["אֵילּוּ", "וָאֵילּוּ", "פְטוּרִין", "מִן", "הַתְּפִילָּה."]) ∧
    ((obligations361 n).1 ≠ (obligations361 n).2 ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ThoseNeededByTheBier
