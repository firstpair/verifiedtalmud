import VerifiedTalmud.Catalog
/-! 5:5:1–2. The flag says whether seller. Boundary. -/
namespace Talmud.SellerMayGlean
open Catalog

def paragraph1 : List String := ["משנה:", "הַמּוֹכֵר", "שָׂדֵהוּ", "הַמּוֹכֵר", "מוּתָּר", "וְהַלּוֹקֵחַ", "אָסוּר.", "לֹא", "יִשְׂכּוֹר", "אָדָם", "אֶת", "הַפּוֹעֵל", "עַל", "מְנָת", "שֶׁיְּלַקֵּט", "בְּנוֹ", "אַחֲרָיו.", "וּמִי", "שֶׁאֵינוּ", "מֵנִיחַ", "אֶת", "הָעֲנִיִים", "לְלַקֵּט", "אוֹ", "שֶׁהוּא", "מֵנִיחַ", "אֶת", "אֶחָד", "וְאֶת", "אֶחָד", "לָאו", "אוֹ", "שֶׁהוּא", "מְסַיֵיעַ", "אֶת", "אֶחָד", "מֵהֶן", "הֲרֵי", "זֶה", "גוֹזֵל", "אֶת", "הָעֲנִיִים.", "עַל", "זֶה", "נֶאֱמַר", "אַל", "תַּסֵּג", "גְּבוּל", "עוֹלָם."]
def paragraph2 : List String := ["הלכה:", "מַתְנִיתָא", "בְּשֶׁמָּכַר", "לוֹ", "שָׂדֵהוּ", "וְקָמָתָהּ.", "אֲבָל", "מָכַר", "לוֹ", "קָמָה", "וְשִׁיֵיר", "לוֹ", "שָׂדֶה", "אֵצֶל", "זֶה", "אֲנִי", "קוֹרֵא", "שָׂדְךָ", "וְאֵצֶל", "זֶה", "אֲנִי", "קוֹרֵא", "קְצִירְךָ."]

def words : List String := paragraph1 ++ paragraph2
abbrev glean5392 (seller : Bool) : Bool := seller

theorem textualCase  :
    ((words.drop 3).take 4 = ["הַמּוֹכֵר", "מוּתָּר", "וְהַלּוֹקֵחַ", "אָסוּר."]) ∧
    (glean5392 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 4 = ["אַל", "תַּסֵּג", "גְּבוּל", "עוֹלָם."]) ∧
    (glean5392 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SellerMayGlean
