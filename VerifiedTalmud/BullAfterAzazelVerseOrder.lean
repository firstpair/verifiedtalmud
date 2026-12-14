import VerifiedTalmud.Catalog
/-! 6:6:2. The first flag marks that the verse after the Azazel goat names the bull and goat; the second would mark a verse naming the reading instead. The parable: one who has set out from Tiberias is already said to live in Sepphoris; the first flag marks setting out. -/
namespace Talmud.BullAfterAzazelVerseOrder
open Catalog

def words : List String := ["הלכה:", "[בָּא", "לוֹ", "אֵצֶל", "פָּרוֹ", "וכו׳.]", "אֲנָן", "תַּנִּינָן.", "בָּא", "לוֹ", "אֵצֶל", "הַפָּר", "וְאֵצֶל", "שָׂעִיר", "הַנִּשְׂרָפִין.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "בָּא", "לוֹ", "כֹהֵן", "גָּדוֹל", "לִקְרוֹת.", "אָמַר", "רִבִּי", "חֲנַנְיָה.", "קְרָאָ", "מְסַיֵיעַ", "לַמַּתְנִיתָן.", "וְהַמְשַׁלֵּחַ", "אֶת", "הַשָּׂעִיר", "לַעֲזָאזֵל", "יְכַבֵּס", "בְּגָדָיו.", "מַה", "כְתִיב", "בַּתְרֵיהּ.", "וְאֵת", "פַּר", "הַחַטָּאת", "וְאֵת", "שְׂעִיר", "הַחַטָּאת.", "אָמַר", "רִבִּי", "מָנָא.", "[וַאֲפִילוּ", "כהן]", "כָאהֵן", "דְּתַנִּינָן", "תַּנָּיָיא", "בָּרְיָיא", "אַתְיָא", "הִיא.", "כְּאִנַּשׁ", "דִּסְלַק", "מִטִּיבֵּרְיָא", "לְצִיפּוֹרִין.", "עַד", "דְּהוּא", "בְטִיבֵּרְיָא", "אָמְרִין.", "בְּצִיפּוֹרִין", "הוּא", "יְתִיב."]

abbrev supportsMishnah (bullNamedNext readingNamedNext : Bool) := bullNamedNext && !readingNamedNext
abbrev saidToDwellThere (setOut arrived : Bool) := setOut || arrived

theorem textualCase (r : Bool) :
    ((words.drop 35).take 9 = ["מַה", "כְתִיב", "בַּתְרֵיהּ.", "וְאֵת", "פַּר", "הַחַטָּאת", "וְאֵת", "שְׂעִיר", "הַחַטָּאת."]) ∧
    (supportsMishnah true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    ((words.drop 59).take 7 = ["עַד", "דְּהוּא", "בְטִיבֵּרְיָא", "אָמְרִין.", "בְּצִיפּוֹרִין", "הוּא", "יְתִיב."]) ∧
    (saidToDwellThere true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BullAfterAzazelVerseOrder
