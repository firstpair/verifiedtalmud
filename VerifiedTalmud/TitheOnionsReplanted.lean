import VerifiedTalmud.Catalog
/-! 9:1:10–11. Count terumah, tithes and the tithe for the poor. One litra of onions was planted and ten were harvested. -/
namespace Talmud.TitheOnionsReplanted
open Catalog

def paragraph10 : List String := ["כֵּן", "הִיא", "מַתְנִיתָא", "חַיֶיבֶת", "בִּתְרוּמָה", "וּבְמַעְשְׂרוֹת", "וּבְמַעֲשֵׂר", "עָנִי."]
def paragraph11 : List String := ["לִיטְרָא", "בְצָלִים", "שֶׁל", "מַעֲשֵׂר", "רִאשׁוֹן", "שֶׁנָּטְעָה", "וַהֲרֵי", "בָהּ", "עֶשֶׂר", "לִיטְרִין", "הֲרֵי", "אֵלּוּ", "חַיָיבוֹת", "בְּמַעְשְׂרוֹת.", "וְאוֹתוֹ", "מַעֲשֵׂר", "רִאשׁוֹן", "שֶׁלָּהֶן", "שֶׁהוּא", "מַפְרִישׁ", "עָלֶיהָ", "תְּרוּמַת", "מַעֲשֵׂר", "וְעַל", "מַה", "שֶׁנָּטַע.", "לִיטְרָא", "בְצָלִים", "שֶׁל", "מַעֲשֵׂר", "שֵׁנִי", "שֶׁנְּטָעָהּ", "הֲרֵי", "בָהּ", "עֶשֶׂר", "לִיטְרִין", "חַיֶיבֶת", "בְּמַעְשְׂרוֹת", "וְחוֹזֵר", "וּפוֹדֶה", "אֶת", "מַעֲשֵׂר", "שֵׁנִי", "שֶׁנָּטַע."]

def words : List String := paragraph10 ++ paragraph11


theorem textualCase (a b c : Nat) :
    ((words.drop 3).take 5 = ["חַיֶיבֶת", "בִּתְרוּמָה", "וּבְמַעְשְׂרוֹת", "וּבְמַעֲשֵׂר", "עָנִי."]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p h : Nat) :
    ((words.drop 13).take 5 = ["שֶׁנָּטְעָה", "וַהֲרֵי", "בָהּ", "עֶשֶׂר", "לִיטְרִין"]) ∧
    (p = 1 → h = 10 → h - p = 9) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TitheOnionsReplanted
