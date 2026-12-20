import VerifiedTalmud.Catalog
import VerifiedTalmud.TownSetbacks
/-! 2:7:2. Hold the tree within the otherwise restricted distance. On the shade account waive the objection on the owner’s ground. The danger account keeps it even there. Apply both explanations to the earlier distance test for a barren tree outside the two specified species. On private ground only the danger rationale preserves this added restriction. -/
namespace Talmud.TheTreeOnPrivateGround
open Catalog

def words : List String := ["הלכה:", "מַרְחִיקִין", "אֶת", "הָאִילָן", "מִן", "הָעִיר", "כול׳.", "מִשֵּׁם", "שֶׁעוֹמֵד", "וּמַאֲפִיל", "אוֹ", "מִשֵּׁם", "שֶׁנִּיאוֹ", "רַע.", "מַה", "מַפְקָה", "מִבֵּינֵיהוֹן.", "הָיָה", "עוֹמֵד", "בְּתוֹךְ", "שֶׁלּוֹ.", "אִין", "תֵּימַר", "מִשֵּׁם", "שֶׁעוֹמֵד", "וּמַאֲפִיל.", "בְּתוֹךְ", "שֶׁלּוֹ", "מוּתָּר.", "וְאִין", "תֵּימַר", "מִשֵּׁם", "שֶׁנִּיאוֹ", "רַע.", "אֲפִילּוּ", "בְּתוֹךְ", "שֶׁלּוֹ", "אָסוּר."]
def context2s7p1 : List String := ["משנה:", "מַרְחִיקִין", "אֶת", "הָאִילָן", "מִן", "הָעִיר", "עֲשְׂרִים", "וְחָמֵשׁ", "אַמָּה", "וְהֶחָרוּב", "וְהַשִּׁיקְמָה", "חֲמִשִּׁים", "אַמָּה.", "אַבָּא", "שָׁאוּל", "אוֹמֵר", "כָּל", "אִילַן", "סְרָק", "חֲמִשִּׁים", "אַמָּה.", "אִם", "הָעִיר", "קָדְמָה", "קוֹצֵץ", "וְאֵינוֹ", "נוֹתֵן", "דָּמִים.", "וְאִם", "הָאִילָן", "קָדַם", "קוֹצֵץ", "וְנוֹתֵן", "דָּמִים.", "סָפֵק", "זֶה", "קָדַם", "וְזֶה", "קָדַם", "קוֹצֵץ", "וְאֵינוֹ", "נוֹתֵן", "דָּמִים.", "מַרְחִיקִין", "גּוֹרֶן", "קְבוּעָה", "מִן", "הָעיר", "חֲמִשִּׁים", "אַמָּה.", "לֹא", "יַעֲשֶׂה", "אָדָם", "גּוֹרֶן", "קְבוּעָה", "בְתוֹךְ", "שֶׁלּוֹ", "אֶלָּא", "אִם", "כֵּן", "יֵשׁ", "לוֹ", "חֲמִשִּׁים", "אַמָּה", "לְכָל", "רוּחַ.", "מַרְחִיק", "מִנְּטִיעוֹתָיו", "שֶׁל", "חֲבֵירוֹ", "וּמִנִּירוֹ", "כְּדֵי", "שֶׁלֹּא", "יַזִּיק."]


open TownSetbacks
def restricted (privateGround danger : Bool) := !privateGround || danger

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((context2s7p1.drop 13).take 3 = ["אַבָּא", "שָׁאוּל", "אוֹמֵר"]) else
  false

theorem distinguishingSite (p : Bool) :
    ((words.drop 7).take 7 = ["מִשֵּׁם", "שֶׁעוֹמֵד", "וּמַאֲפִיל", "אוֹ", "מִשֵּׁם", "שֶׁנִּיאוֹ", "רַע."] ∧
     (words.drop 17).take 4 = ["הָיָה", "עוֹמֵד", "בְּתוֹךְ", "שֶׁלּוֹ."]) ∧
    (restricted p false ≠ restricted p true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem withinTheExtraBand (d : Nat) :
    (inPassage «abba-shaul» = true ∧
     (context2s7p1.drop 16).take 5 = ["כָּל", "אִילַן", "סְרָק", "חֲמִשִּׁים", "אַמָּה."] ∧
     (words.drop 26).take 3 = ["בְּתוֹךְ", "שֶׁלּוֹ", "מוּתָּר."] ∧
     (words.drop 34).take 4 = ["אֲפִילּוּ", "בְּתוֹךְ", "שֶׁלּוֹ", "אָסוּר."]) ∧
    ((25 ≤ d ∧ ¬ compliant «abba-shaul» True d ∧ restricted true true ≠ restricted true false) ↔ 25 ≤ d ∧ d < 50) := by
  refine ⟨by decide, ?_⟩
  simp [compliant, restricted] <;> omega

end Talmud.TheTreeOnPrivateGround
