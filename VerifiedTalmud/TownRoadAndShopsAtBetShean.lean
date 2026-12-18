import VerifiedTalmud.Catalog
/-! 1:4:1. Compare the two expressly permitted locations opposite the site of worship. A false flag only records that this permission does not cover the location. Keep the road test separate from the Bet Shean ruling about decorated shops. The first output is permission to use the road and the second is permission to use the shop. -/
namespace Talmud.TownRoadAndShopsAtBetShean
open Catalog

def words : List String := ["משנה:", "עִיר", "שֶׁיֶּשׁ", "בָּהּ", "עֲבוֹדָה", "זָרָה", "חוּצָה", "לָהּ", "מוּתָּר.", "הָיָה", "חוּצָה", "לָהּ", "עֲבוֹדָה", "זָרָה", "תּוֹכָהּ", "מוּתָּר.", "מַהוּ", "לֵילֵךְ", "לְשָׁם", "בִּזְמַן", "שֶׁהַדֶּרֶךְ", "מְיוּחֶדֶת", "לְאוֹתוֹ", "מָקוֹם", "אָסוּר.", "וְאִם", "הָיָה", "יָכוֹל", "לְהַלֵּךְ", "בָּהּ", "לְמָקוֹם", "אַחֵר", "מוּתָּר.", "עִיר", "שֶׁיֶּשׁ", "בָּהּ", "עֲבוֹדָה", "זָרָה", "וְהָיוּ", "בָהּ", "חֲנוּיוֹת", "מְעוּטָּרוֹת", "וְשֶׁאֵינָן", "מְעוּטָּרוֹת", "זֶה", "הָיָה", "מַעֲשֶׂה", "בְּבֵית", "שְׁאָן", "וְאָמְרוּ", "חֲכָמִים", "הַמְעוּטָּרוֹת", "אֲסוּרוֹת", "וְשֶׁאֵינָן", "מְעוּטָּרוֹת", "מוּתָּרוֹת:"]

abbrev location1771 (worshipInside visitInside : Bool) := worshipInside != visitInside
abbrev routeAndShop1771 (otherDestination decorated : Bool) := (otherDestination, !decorated)

theorem textualCase (w v : Bool) :
    ((words.drop 1).take 8 = ["עִיר", "שֶׁיֶּשׁ", "בָּהּ", "עֲבוֹדָה", "זָרָה", "חוּצָה", "לָהּ", "מוּתָּר."] ∧
     (words.drop 9).take 7 = ["הָיָה", "חוּצָה", "לָהּ", "עֲבוֹדָה", "זָרָה", "תּוֹכָהּ", "מוּתָּר."]) ∧
    (location1771 w v = true ↔ (w = true ∧ v = false) ∨ (w = false ∧ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases v <;> decide

theorem consequence (a d : Bool) :
    ((words.drop 25).take 8 = ["וְאִם", "הָיָה", "יָכוֹל", "לְהַלֵּךְ", "בָּהּ", "לְמָקוֹם", "אַחֵר", "מוּתָּר."] ∧
     (words.drop 44).take 5 = ["זֶה", "הָיָה", "מַעֲשֶׂה", "בְּבֵית", "שְׁאָן"] ∧
     (words.drop 51).take 5 = ["הַמְעוּטָּרוֹת", "אֲסוּרוֹת", "וְשֶׁאֵינָן", "מְעוּטָּרוֹת", "מוּתָּרוֹת:"]) ∧
    (routeAndShop1771 a d = (true,false) ↔ a = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.TownRoadAndShopsAtBetShean
