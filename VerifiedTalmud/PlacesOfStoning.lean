import VerifiedTalmud.Catalog
/-! 4:4:12. Place 0 is the door of her father’s house, 1 the place of the offense and 2 the door of the court. The model lets a gentile city override the other cases. Count the offense, the discovery, the trial and the stoning. Which Rabbi Yose answers the teaching of Rabbi Ḥiyya is not modeled. -/
namespace Talmud.PlacesOfStoning
open Catalog

def words : List String := ["תַּנֵּי.", "נַעֲרָה", "מְאוֹרָסָה", "שֶׁזִּינָת", "סוֹקְלִין", "אוֹתָהּ", "עַל", "פֶּתַח", "בֵּית", "אָבִיהָ.", "אֵין", "לָהּ", "פֶּתַח", "בֵּית", "אָבִיהָ", "סוֹקְלִין", "אוֹתָהּ", "בְּמָקוֹם", "שֶׁזִּינָת.", "אִם", "הָיְתָה", "עִיר", "שֶׁלְּגוֹיִם", "סוֹקְלִין", "אוֹתָהּ", "עַל", "פֶּתַח", "בֵּית", "דִּין.", "וְהָעוֹבֵד", "עֲבוֹדָה", "זָרָה", "סוֹקְלִין", "אוֹתוֹ", "בְּמָקוֹם", "שֶׁעָבַד.", "וְאִם", "הָיְתָה", "עִיר", "שֶׁלְּגוֹיִם", "סוֹקְלִין", "אוֹתוֹ", "עַל", "פֶּתַח", "בֵּית", "דִּין.", "וְהָתַנֵּי", "רִבִּי", "חִיָיה.", "הוֹצֵא", "אֶת", "הַמְקַלֵּל", "מִחוּץ", "לַמַּחֲנֶה.", "מְלַמֵּד", "שֶׁבֵּית", "דִּין", "מִבִּפְנִים", "וּבֵית", "הַסְּקִילָה", "מִבַּחוּץ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "שַׁנְיָיא", "הִיא.", "הוּא", "שַׁעַר", "שֶקִּילְקֵל", "בּוֹ", "הוּא", "שַׁעַר", "שֶׁנִּמְצָא", "בוֹ", "הוּא", "שַׁעַר", "שֶׁנִּידּוֹן", "בּוֹ", "הוּא", "שַׁעַר", "שֶׁנִּסְקַל", "בּוֹ.", "כִּי", "עָשְׂתָה", "נְבָלָה", "בְּיִשְׂרָאֵל.", "נִבְּלָה", "זוֹ", "כָל", "יִשְׂרָאֵל.", "שֶׁבָּא", "לִזְנוֹת", "בֵּית", "אָבִיהָ", "יָבוֹאוּ", "גִידּוּלִים", "רָעִים", "שָׁגִּדְּלוּ", "יִתְנַבְּלוּ", "הֵן", "וְגִידּוּלָן."]

abbrev place (hasDoor gentileCity : Bool) : Nat := if gentileCity then 2 else if hasDoor then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 48).take 1 = ["חִיָיה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 4).take 6 = ["סוֹקְלִין", "אוֹתָהּ", "עַל", "פֶּתַח", "בֵּית", "אָבִיהָ."] ∧
     (words.drop 15).take 4 = ["סוֹקְלִין", "אוֹתָהּ", "בְּמָקוֹם", "שֶׁזִּינָת."] ∧
     (words.drop 23).take 6 = ["סוֹקְלִין", "אוֹתָהּ", "עַל", "פֶּתַח", "בֵּית", "דִּין."]) ∧
    (place true false = 0 ∧ place false false = 1 ∧ place true true = 2 ∧ place false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c d : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 66).take 16 = ["הוּא", "שַׁעַר", "שֶקִּילְקֵל", "בּוֹ", "הוּא", "שַׁעַר", "שֶׁנִּמְצָא", "בוֹ", "הוּא", "שַׁעַר", "שֶׁנִּידּוֹן", "בּוֹ", "הוּא", "שַׁעַר", "שֶׁנִּסְקַל", "בּוֹ."]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PlacesOfStoning
