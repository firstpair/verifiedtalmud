import VerifiedTalmud.Catalog
/-! 10:12:3. Hold the underlying acts fixed. Compare only the stated requirement for the relevant product with Bar Kappara’s treatment of the no-need case. Distinguish the general paired list from the specific application. This compares predicates without asserting that both products arise from one act. -/
namespace Talmud.KapparaNeedComparison
open Catalog

def words : List String := ["חוֹתְכִין", "יַבֶּלֶת", "בַּמִּקְדָּשׁ", "אֲבָל", "לֹא", "בַמְּדִינָה.", "תַּמָּן", "תַּנִּינָן.", "חֲתִיכַת", "יַבַּלְתּוֹ", "אֵין", "דּוֹחִין.", "וְהָכָא", "אַתְּ", "אֲמַר", "הָכֵין.", "רִבִּי", "סִימוֹן", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "בְשֵׁם", "רִבִּי", "פְּדָת.", "מִפְּנֵי", "קִילְקוּל", "פַּיִיסוֹת.", "אָמַר", "רִבִּי.", "וְהֵן", "שֶׁהִפִּיסוּ.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּשֵׁם", "לֵוִי", "סוֹבַיָיה.", "בֵּין", "בְּנִפְרֶכֶת", "בֵּין", "בְּשֶׂאֵינָהּ", "נִפְרֶכֶת.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יָקִים", "אָמַר.", "כָּאן", "בְּלַחָה", "כָּאן", "בִּיבֵישָׁה.", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָא", "אָמַר.", "כָּאן", "בְּיָד", "כָּאן", "בְּכֶלִי.", "אַתְיָא", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "יָקִים", "כְּבַר", "קַפָּרָא.", "וּדְרִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "כְרִבִּי", "יוֹחָנָן.", "דְּתַנֵּי.", "כָּל", "הַמְקַלְקְלִין", "פְּטוּרִין", "חוּץ", "מִמַּבְעִיר", "וְהָעוֹשֶׁה", "חַבּוּרָה.", "בַּר", "קַפַּרָא", "אָמַר.", "אֲפִילוּ", "אֵינוֹ", "צָרִיךְ", "לְדָם", "אֵינוֹ", "צָרִיךְ", "לְאֶפֶר.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "והוּא", "שֶׁיְּהֵא", "צָרִיךְ", "לְדָם", "אוֹ", "לְאֶפֶר.", "רִבִּי", "אָחָא", "רִבִּי", "חֲנִינְה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כָאן", "וְכָאן", "בְּלַחָה", "אֲנָן", "קַיָימִין.", "וְהוּא", "שֶׁיְּהֵא", "צָרִיךְ", "לְדָם."]

abbrev needs (blood ashes : Bool) := blood = true ∨ ashes = true

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 86).take 1 = ["קַפַּרָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 76).take 1 = ["יוֹחָנָן."]) else
  false

theorem textualCase (b a : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 85).take 3 = ["בַּר", "קַפַּרָא", "אָמַר."] ∧
     (words.drop 88).take 7 = ["אֲפִילוּ", "אֵינוֹ", "צָרִיךְ", "לְדָם", "אֵינוֹ", "צָרִיךְ", "לְאֶפֶר."] ∧
     (words.drop 98).take 6 = ["והוּא", "שֶׁיְּהֵא", "צָרִיךְ", "לְדָם", "אוֹ", "לְאֶפֶר."]) ∧
    (¬ needs b a ↔ b = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

theorem consequence (b a : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 98).take 6 = ["והוּא", "שֶׁיְּהֵא", "צָרִיךְ", "לְדָם", "אוֹ", "לְאֶפֶר."] ∧
     (words.drop 116).take 4 = ["וְהוּא", "שֶׁיְּהֵא", "צָרִיךְ", "לְדָם."]) ∧
    ((needs b a ∧ b = false) ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.KapparaNeedComparison
