import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 1:2:7. The first flag marks illness, the second flight. The verse “in the seventh he shall go free gratis” includes the ill slave. “Six years he shall work” excludes him, since he was not under his master’s control; Rav Hoshaia then asks about illness followed by flight, and Rebbi Ḥiyya bar Ada answers from the rebellious wife. -/
namespace Talmud.IllnessCountsFlightDoesNot
open Catalog

def words : List String := ["מְנַיִין", "אֲפִילוּ", "חָלָה.", "תַּלְמוּד", "לוֹמַר", "וּבַשְׁבִיעִית", "יֵצֵא", "לַחָפְשִׁי", "חִנָּם.", "יָכוֹל", "אֲפִילוּ", "בָרַח.", "תַּלְמוּד", "לוֹמַר", "שֵׁשׁ", "שָׁנִים", "יַעֲבֹד.", "מָה", "רָאִיתָ", "לְרַבּוֹת", "אֶת", "זֶה", "וּלְהוֹצִיא", "אֶת", "זֶה.", "אַחַר", "שֶׁרִיבָה", "הַכָּתוּב", "מִיעֵט.", "מַרְבֶּה", "אֲנִי", "אֶת", "זֶה", "שֶׁהוּא", "בִרְשׁוּתוֹ", "וּמוֹצִיא", "אֶת", "זֶה", "שֶׁאֵינוֹ", "בִרְשׁוּתוֹ.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "אָמַר.", "רַב", "הוֹשַׁעְיָה", "בְעָא.", "נִיחָא", "חָלָה", "וְאַחַר", "כָּךְ", "בָּרַח", "מַשְׁלִם.", "בָּרַח", "וְאַחַר", "כָּךְ", "חָלָה.", "אָמַר", "רִבִּי", "חִיָיה", "בַּר", "אָדָא.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "הַמּוֹרֶדֶת", "עַל", "בַּעֲלָהּ", "כּוֹתְבִין", "לוֹ", "אִיגֶּרֶת", "מֶרֶד", "עַל", "כְּתוּבָּתָהּ.", "וְהָתַנֵּי", "רִבִּי", "חִיָּא.", "נִדָּה", "וְחוֹלָה", "וָאֲרוּסָה", "וְשׁוֹמֶרֶת", "יָבָם", "כּוֹתְבִין", "לוֹ", "אִיגֶּרֶת", "מֶרֶד", "עַל", "כְּתוּבָּתָהּ.", "מָה", "אֲנָן", "קַיָימִין.", "אִם", "בְּשֶׁמָּרְדָה", "עָלָיו", "וְהִיא", "נִידָה.", "הַתּוֹרָה", "הִמְרִידָתָהּ", "עָלָיו.", "אֶלָּא", "כֵן", "אֲנָן", "קַיָימִין", "בְּשֶׁמָּרְדָה", "עָלָיו", "עַד", "שֶׁלֹּא", "בָּאָת", "נִידָּה", "וּבָאָת", "לַנִּידָּה.", "הֲרֵי", "אֵינָהּ", "רְאוּיָה", "לִמְרוֹד", "וְאַתְּ", "אוֹמֵר.", "כּוֹתֵב.", "אַף", "הָכָא", "בָּרַח", "וְאַחַר", "כָּךְ", "חָלָה", "מַשְׁלִם.", "דּוּ", "יְכִיל", "לְמֵימַר", "לֵיהּ.", "אִילּוּ", "הֲוֵית", "גַּבַּאי", "לָא", "אַבְאַשָׁתָא.", "אָמַר", "רִבִּי", "חִינְנָא.", "אֲפִילוּ", "עַל", "קַדְמִיתָא", "אַתְיָיא", "הִיא.", "חָלָה", "וְאַחַר", "כָּךְ", "בָּרַח", "מַשְׁלִם.", "דּוּ", "יְכִיל", "מֵימַר", "לֵיהּ.", "אִילּוּ", "הֲוֵיתָה", "גַּבַּאי", "אִינְשַׁמָת", "בִּפְרִיעַ."]

abbrev countsTowardSix (ill fled : Bool) := !fled

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hiyya-b-ada» then decide ((words.drop 60).take 3 = ["חִיָיה", "בַּר", "אָדָא."]) else
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 41).take 3 = ["בּוּן", "בַּר", "חִיָיה"]) else
  if p = «rav-hoshaya» then decide ((words.drop 46).take 1 = ["הוֹשַׁעְיָה"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-hiyya-b-ada» = true ∧
     inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 0).take 3 = ["מְנַיִין", "אֲפִילוּ", "חָלָה."]) ∧
    (countsTowardSix true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-hiyya-b-ada» = true ∧
     inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 9).take 3 = ["יָכוֹל", "אֲפִילוּ", "בָרַח."]) ∧
    (countsTowardSix false true = false ∧ countsTowardSix true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IllnessCountsFlightDoesNot
