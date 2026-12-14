import VerifiedTalmud.Catalog
/-! 5:4:2. The first flag marks one who owns all the produce, the second that the separation is the great terumah. An owner may separate; “you” excludes partners, guardians and one who separates what is not his. The flags mark a full owner and great terumah. Partners may separate great terumah but not the terumah of the tithe. The paragraph names no one. -/
namespace Talmud.PartnersAndGreatTerumah
open Catalog

def words : List String := ["הלכה:", "יְתוֹמִים", "שֶׁסָּמְכוּ", "אֶצֶל", "בַּעַל", "הַבַּיִת", "כול׳.", "אַתֶּם", "פְּרָט", "לְשׁוּתָפִין.", "אַתֶּם", "פְּרָט", "לָאֶפִּיטְרוֹפּוֹס.", "אַתֶּם", "פְּרָט", "לְתוֹרֵם", "שֶׁאֵינוֹ", "שֶׁלּוֹ.", "אַתֶּם", "פְּרָט", "לְשׁוּתָפִין.", "וְהָתַנִּינָן", "הַשּׁוּתָפִין", "שֶׁתָּרְמוּ.", "אֶלָּא", "כָּאן", "בִּתְרוּמָה", "גְדוֹלָה", "כָּאן", "בִּתְרוּמַת", "מַעֲשֵׂר.", "כְּלוּם", "לָמְדוּ", "תְרוּמָה", "גְדוֹלָה", "לֹא", "מִתְּרוּמַת", "מַעֲשֵׂר.", "אֶלָּא", "כָּאן", "לַהֲלָכָה", "כָּאן", "לְמַעֲשֶׂה.", "אַתֶּם", "פְּרָט", "לָאֶפִּיטְרוֹפּוֹס.", "וְהָתַנְיָא", "יְתוֹמִים", "שֶׁסָּמְכוּ", "אֵצֶל", "בַּעַל", "הַבַּיִת", "אוֹ", "שֶׁמִּינֶּה", "לָהֶן", "אֲבִיהֶן", "אֶפִּיטְרוֹפּוֹס", "חַיָיב", "לְעַשֵּׂר", "פֵּירוֹתֵיהֶן.", "חֲבֵרַיָיא", "אָמְרִין.", "כָּאן", "לְאֶפִּיטְרוֹפִּין", "לְעוֹלָם", "כָּאן", "לְאֶפִּיטְרוֹפִּין", "לְשָׁעָה.", "רִבִּי", "יוֹסֵי", "בָּעֵי.", "אִם", "בְּאֶפִּיטְרוֹפִּין", "לְעוֹלָם.", "וְדָא", "דְתַנֵּי.", "מוֹכֵר", "הוּא", "עֲבָדִים", "אֲבָל", "לֹא", "קַרְקָעוֹת.", "אֶלָּא", "כָן", "בְּיָתוֹם", "גָּדוֹל", "כָּאן", "בְּיָתוֹם", "קָטָן."]

abbrev validSeparation (ownsAll greatTerumah : Bool) := ownsAll || greatTerumah

theorem textualCase (g : Bool) :
    ((words.drop 14).take 3 = ["פְּרָט", "לְתוֹרֵם", "שֶׁאֵינוֹ"]) ∧
    (validSeparation true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    ((words.drop 24).take 4 = ["אֶלָּא", "כָּאן", "בִּתְרוּמָה", "גְדוֹלָה"]) ∧
    (validSeparation false true = true ∧ validSeparation false false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.PartnersAndGreatTerumah
