import VerifiedTalmud.Catalog
/-! 3:2:2. Rabbi Yishmael hears two reports of confidence without continuous attention. Restrict the model to the extra precaution under discussion. Intended use distinguishes the decisions precisely when continuous supervision is absent. The first seven words of the initial report match exactly. The two closing rulings differ in the preposition for sacred use, then agree word for word in excluding teruma. -/
namespace Talmud.YishmaelAndTwoUnnoticedContacts
open Catalog

def words : List String := ["הלכה:", "תַּנֵּי.", "מַעֲשֶׂה", "בְאִשָּׁה", "אַחַת", "שֶׁהָיְתָה", "אוֹרֶגֶת", "בֶּגֶד", "אֶחָד", "בְּטַהֲרָה", "וּבָאת", "אֶצֶל", "רִבִּי", "יִשְׁמָעֵאל", "לְהִישָּׁאֵל", "לוֹ.", "אָמְרָה", "לוֹ.", "יוֹדַעַת", "אָנִי", "שֶׁלֹּא", "נִיטְמָא.", "אֶלָּא", "שֶׁלֹּא", "נָתַתִּי", "דַּעְתִּי", "לְשׁוֹמְרוֹ.", "מִתּוֹךְ", "שֶׁהוּא", "בוֹדְקָהּ", "אָמְרָה", "לוֹ.", "נִידָּה", "בָאָת", "וּמָתְחָה", "עִימִּי", "בַּחֶבֶל.", "בְּאוֹתָהּ", "הַשָּׁעָה", "אָמַר", "רִבִּי", "יִשְׁמָעֵאל.", "גְּדוּלִים", "הֵם", "דִּבְרֵי", "חֲכָמִים", "שֶׁאָמְרוּ.", "כֵּלִים", "הַנִּגְמָרִים", "בְּטַהֲרָה", "צְרִיכִין", "טְבִילָה", "לַקּוֹדֶשׁ", "אֲבָל", "לֹא", "לַתְּרוּמָה.", "שׁוּב", "מַעֲשֶׂה", "בְאִשָּׁה", "אַחַת", "שֶׁהָיְתָה", "אוֹרֶגֶת", "מִטְפַּחַת", "אַחַת", "בְּטַהֲרָה", "וּבָאת", "אֶצֶל", "רִבִּי", "יִשְׁמָעֵאל", "לְהִישָּׁאֵל", "לוֹ.", "אָמְרָה", "לוֹ.", "יוֹדַעַת", "אָנִי", "שֶׁלֹּא", "נִיטְמָא.", "אֶלָּא", "שֶׁלֹּא", "נָתַתִּי", "דַּעְתִּי", "לְשׁוֹמְרוֹ.", "מִתּוֹךְ", "שֶׁהוּא", "בוֹדְקָהּ", "אָמְרָה", "לוֹ.", "נִפְסְקָה", "נֵימָא", "אַחַת", "וּקְשַׁרְתִּיהָ", "בְפִי.", "בְּאוֹתָהּ", "הַשָּׁעָה", "אָמַר", "רִבִּי", "יִשְׁמָעֵאל.", "גְּדוֹלִים", "הֵן", "דִּבְרֵי", "חֲכָמִים", "שֶׁאָמְרוּ.", "כֵּלִים", "הַנִּגְמָרִין", "בְּטַהֲרָה", "צְרִיכִין", "טְבִילָה", "בַקּוֹדֶשׁ", "אֲבָל", "לֹא", "לַתְּרוּמָה."]

def need (sacred guarded : Bool) := sacred && !guarded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 12).take 2 = ["רִבִּי", "יִשְׁמָעֵאל"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 18).take 4 = ["יוֹדַעַת", "אָנִי", "שֶׁלֹּא", "נִיטְמָא."] ∧
     (words.drop 22).take 5 = ["אֶלָּא", "שֶׁלֹּא", "נָתַתִּי", "דַּעְתִּי", "לְשׁוֹמְרוֹ."] ∧
     (words.drop 50).take 6 = ["צְרִיכִין", "טְבִילָה", "לַקּוֹדֶשׁ", "אֲבָל", "לֹא", "לַתְּרוּמָה."]) ∧
    (need true g ≠ need false g ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 32).take 5 = ["נִידָּה", "בָאָת", "וּמָתְחָה", "עִימִּי", "בַּחֶבֶל."] ∧
     (words.drop 87).take 5 = ["נִפְסְקָה", "נֵימָא", "אַחַת", "וּקְשַׁרְתִּיהָ", "בְפִי."] ∧
     (words.drop 105).take 6 = ["צְרִיכִין", "טְבִילָה", "בַקּוֹדֶשׁ", "אֲבָל", "לֹא", "לַתְּרוּמָה."]) ∧
    ((words.drop 18).take 7 = (words.drop 73).take 7 ∧ (words.drop 53).take 3 = words.drop 108 ∧ words[52]? ≠ words[107]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YishmaelAndTwoUnnoticedContacts
