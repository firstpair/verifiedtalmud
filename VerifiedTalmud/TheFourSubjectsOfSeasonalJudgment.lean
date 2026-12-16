import VerifiedTalmud.Catalog
/-! 1:3:1. Use the four occasions and subjects in textual order. The classification represents the mishna’s account of judgment. People denotes the universal human subject of this clause. Leave the image of bene maron uninterpreted. -/
namespace Talmud.TheFourSubjectsOfSeasonalJudgment
open Catalog

def words : List String := ["משנה:", "בְּאַרְבָּעָה", "פְרָקִים", "הָעוֹלָם", "נִידּוֹן", "בַּפֶּסַח", "עַל", "הַתְּבוּאָה.", "בָּעֲצֶרֶת", "עַל", "פֵּרוֹת", "הָאִילָן.", "וּבְרֹאשׁ", "הַשָּׁנָה", "כָּל", "בָּאֵי", "הָעוֹלָם", "עוֹבְרִין", "לְפָנָי", "כִּבְנֵי", "מָרוֹן", "שֶׁנֶּאֱמַר", "הַיּוֹצֵר", "יַחַד", "לִבָּם", "הַמֵּבִין", "אֶל", "כָּל", "מַעֲשֵׂיהֶם.", "וּבֶחָג", "נִדּוֹנִין", "עַל", "הַמָּיִם:"]

inductive Season1164 where
  | passover | weeks | newYear | booths
  deriving DecidableEq
inductive Subject1164 where
  | grain | fruit | people | water
  deriving DecidableEq
open Season1164 Subject1164
def subject1164 : Season1164 → Subject1164
  | passover => grain
  | weeks => fruit
  | newYear => people
  | booths => water

theorem textualCase (a b : Season1164) :
    ((words.drop 1).take 11 = ["בְּאַרְבָּעָה", "פְרָקִים", "הָעוֹלָם", "נִידּוֹן", "בַּפֶּסַח", "עַל", "הַתְּבוּאָה.", "בָּעֲצֶרֶת", "עַל", "פֵּרוֹת", "הָאִילָן."] ∧
     (words.drop 12).take 9 = ["וּבְרֹאשׁ", "הַשָּׁנָה", "כָּל", "בָּאֵי", "הָעוֹלָם", "עוֹבְרִין", "לְפָנָי", "כִּבְנֵי", "מָרוֹן"] ∧
     (words.drop 29).take 4 = ["וּבֶחָג", "נִדּוֹנִין", "עַל", "הַמָּיִם:"]) ∧
    (subject1164 a = subject1164 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s : Season1164) :
    ((words.drop 12).take 17 = ["וּבְרֹאשׁ", "הַשָּׁנָה", "כָּל", "בָּאֵי", "הָעוֹלָם", "עוֹבְרִין", "לְפָנָי", "כִּבְנֵי", "מָרוֹן", "שֶׁנֶּאֱמַר", "הַיּוֹצֵר", "יַחַד", "לִבָּם", "הַמֵּבִין", "אֶל", "כָּל", "מַעֲשֵׂיהֶם."]) ∧
    (subject1164 s = people ↔ s = newYear) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheFourSubjectsOfSeasonalJudgment
