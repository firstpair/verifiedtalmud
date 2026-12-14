import VerifiedTalmud.Catalog
/-! 7:5:6. Five groups mixed their hides and one hide showed a wart. A true flag marks a group belonging to the mixture. All five are in doubt and all are exempt. The discussion first assigns this to Rabbi Natan. -/
namespace Talmud.FiveGroupsMixedHides
open Catalog

def words : List String := ["חָמֵשׁ", "חֲבוּרוֹת", "שֶׁנִּתְעָרְבו", "עוֹרוֹת", "פִּסְחֵיהֶן", "וְנִמְצֵאת", "יַבּוֹלֶת", "בְּעוֹרָהּ", "שֶׁלְאַחַת", "מֵהֶן.", "כּוּלְּהֹן", "יֵצְאוּ", "לְבֵית", "הַשְּׂרֵיפָה", "וּפְטוּרִין", "מִלַּעֲשׂוֹת", "פֶּסַח", "שֵׁינִי.", "סָבְרִין", "מֵימַר", "דְּרִבִּי", "נָתָן", "הִיא.", "תִּיפְתָּר", "דִּבְרֵי", "הַכֹּל", "בְּמִיטָּמֵא", "בִּסְפֵק", "קֶבֶר", "הַתְּהוֹם.", "וּכְרִבִּי", "נָתָן", "זוֹרֵק", "אֶת", "הַדָּם."]

abbrev exemptFromSecond (doubtfulGroup : Bool) := doubtfulGroup

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 21).take 1 = ["נָתָן"]) else
  false

theorem textualCase (g bad : Nat) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 0).take 10 = ["חָמֵשׁ", "חֲבוּרוֹת", "שֶׁנִּתְעָרְבו", "עוֹרוֹת", "פִּסְחֵיהֶן", "וְנִמְצֵאת", "יַבּוֹלֶת", "בְּעוֹרָהּ", "שֶׁלְאַחַת", "מֵהֶן."]) ∧
    (g = 5 → bad = 1 → g - bad = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 10).take 8 = ["כּוּלְּהֹן", "יֵצְאוּ", "לְבֵית", "הַשְּׂרֵיפָה", "וּפְטוּרִין", "מִלַּעֲשׂוֹת", "פֶּסַח", "שֵׁינִי."]) ∧
    (exemptFromSecond d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FiveGroupsMixedHides
