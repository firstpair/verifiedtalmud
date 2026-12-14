import VerifiedTalmud.Catalog
/-! 9:2:16–17. He adds that God is faithful to His word; the first flag marks his version, the second that a promise is in view. Rebbi Ḥiyya is assumed to be Rebbi Ḥiyya bar Abba. The plain blessing names the remembered covenant; Rebbi Joḥanan’s version adds faithfulness to it. -/
namespace Talmud.FaithfulInHisWordAndCovenant
open Catalog

def paragraph16 : List String := ["הָעוֹבֵר", "בֵּין", "הַקְּבָרוֹת", "מַהוּ", "אוֹמֵר", "בָּרוּךְ", "אַתָּה", "יי", "מְחַיֵּה", "הַמֵּתִים.", "רִבִּי", "חִיָיא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "בָּרוּךְ", "נֶאֱמָן", "בִּדְבָרוֹ", "וּמְחַיֵּה", "מֵתִים.", "רִבִּי", "חִיָיא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "הַיּוֹדֵעַ", "מִסְפַּרְכֶם", "הוּא", "יְעוֹרֵר", "אֶתְכֶם", "הוּא", "יְגַלֶּה", "אֶת", "הֶעָפָר", "מֵעַל", "עֵינֵיכֶם.", "בָּרוּךְ", "אַתָּה", "יי", "מְחַיֵּה", "הַמֵּתִים.", "רִבִּי", "אֶלְעָזָר", "בְּשֵׁם", "רִבִּי", "חֲנִינָא", "אֲשֶׁר", "יָצַר", "אֶתְכֶם", "בַּדִּין", "וְכִלְכֵּל", "אֶתְכֶם", "בַּדִּין.", "וְסִילֵּק", "אֶתְכֶם", "בַּדִּין.", "וְעָתִיד", "לְהַחֲיוֹתְכֶם", "בַּדִּין.", "הַיּוֹדֵעַ", "מִסְפַּרְכֶם", "הוּא", "יְגַלֶּה", "עָפָר", "מֵעֵינֵיכֶם.", "בָּרוּךְ", "מְחַיֵּה", "הַמֵּתִים.", "[הֲדָא", "דְתֵימַר]", "בְּמֵיתֵי", "יִשְׂרָאֵל.", "אֲבָל", "בְּמֵיתֵי", "אוּמּוֹת", "הָעוֹלָם", "אוֹמֵר", "בּוּשָׁה", "אִמְּכֶם", "מְאֹד", "חָפְרָה", "יוֹלַדְתְּכֶם", "וגוֹ׳."]
def paragraph17 : List String := ["הָרוֹאֶה", "הַקֶּשֶׁת", "בֶּעָנָן", "אוֹמֵר", "בָּרוּךְ", "אַתָּה", "יי", "זוֹכֵר", "הַבְּרִית.", "רִבִּי", "חִיָיא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "נֶאֱמָן", "בִּבְרִיתוֹ", "וְזוֹכֵר", "הַבְּרִית."]

def words : List String := paragraph16 ++ paragraph17
abbrev addsFaithful (johananVersion promiseInView : Bool) := johananVersion && promiseInView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 11).take 1 = ["חִיָיא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 42).take 1 = ["אֶלְעָזָר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 45).take 1 = ["חֲנִינָא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 15).take 4 = ["בָּרוּךְ", "נֶאֱמָן", "בִּדְבָרוֹ", "וּמְחַיֵּה"]) ∧
    (addsFaithful true true = true ∧ addsFaithful false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 97).take 4 = ["נֶאֱמָן", "בִּבְרִיתוֹ", "וְזוֹכֵר", "הַבְּרִית."]) ∧
    (addsFaithful true true = true ∧ addsFaithful true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FaithfulInHisWordAndCovenant
