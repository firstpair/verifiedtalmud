import VerifiedTalmud.Catalog
/-! 1:1:23–24. The flags mark that he put his two hands under her feet and that she walked on them to her couch. The service is complete only with both. The flags mark that his mother wants to wash his feet and drink the water, and that the sages hold this to be her honour. He must yield only when both hold. Rabbi Yishmael is the Tanna Rabbi Yishmael ben Elisha. -/
namespace Talmud.MothersOfTarfonAndYishmael
open Catalog

def paragraph23 : List String := ["אִמּוֹ", "שֶׁל", "רִבִּי", "טַרְפוֹן", "יָרְדָה", "לְטַיֵיל", "לְתוֹךְ", "חֲצֵירָהּ", "בְּשַׁבָּת.", "וְהָלַךְ", "רִבִּי", "טַרְפוֹן", "וְהִנִּיחַ", "שְׁתֵּי", "יָדָיו", "תַּחַת", "פַּרְסוֹתֶיהָ", "וְהָיְתָה", "מְהַלֶּכֶת", "עֲלֵיהֶן", "עַד", "שֶׁהִגִּיעָה", "לְמִיטָּתָהּ.", "פַּעַם", "אַחַת", "חָלָה", "וְנִכְנְסוּ", "חֲכָמִים", "לְבַקְּרוֹ", "אָמְרָה", "לָהֶן", "הִתְפַּלְלוּ", "עַל", "טַרְפוֹן", "בְּנִי", "שֶׁהוּא", "נוֹהֵג", "בִּי", "כָּבוֹד", "יוֹתֵר", "מִדַּאי.", "אָמְרוּ", "לָהּ", "מַהוּ", "עֲבַד", "לֵיךְ", "וְתַנְיַית", "לְהוֹן", "עוּבְדָּא", "אָמְרוּ", "לָהּ", "אֲפִילוּ", "עוֹשֶׂה", "כֵן", "אֶלֶף", "אֲלָפִים", "אַדַּיִין", "לַחֲצִי", "כָבוֹד", "שֶׁאָמְרָה", "תוֹרָה", "לֹא", "הִגִּיעַ."]
def paragraph24 : List String := ["אִמּוֹ", "שֶׁל", "רִבִּי", "יִשְׁמָעֵאל", "בָּאָה", "וְקָבְלָה", "עָלָיו", "לְרַבּוֹתֵינוּ", "אָמַר", "לָהֶן", "גְּעוּרוּ", "בְיִשְׁמָעֵאל", "בְּנִי", "שֶׁאֵינוֹ", "נוֹהֵג", "בִּי", "בְּכָבוֹד.", "בְּאוֹתָהּ", "שָׁעָה", "נִתְכַּרְכְּמוּ", "פְנֵיהֶן", "שֶׁל", "רַבּוֹתֵינוּ", "אָמְרוּ", "אֵיפְשָׁר", "לֵית", "רִבִּי", "יִשְׁמָעֵאל", "נוֹהֵג", "בִּכְבוֹד", "אֲבֹתָיו.", "אָמְרוּ", "לָהּ", "מַה", "עֲבַד", "לֵיךְ.", "אָמְרָה", "כְדּוּ", "נְפַק", "מִבֵּית", "וַועֲדָה", "אֲנָא", "בְּעָיָא", "מִשְׁזְגָה", "רִיגְלוֹי", "וּמִישְׁתֵּי", "מֵהֶן", "וְלָא", "שְׁבִיק", "לִי.", "אָמְרוּ", "לוֹ", "הוֹאִיל", "וְהוּא", "רְצוֹנָהּ", "הוּא", "כְבוֹדָהּ."]

def words : List String := paragraph23 ++ paragraph24
abbrev servedHer (handsUnderFeet sheWalked : Bool) : Bool := handsUnderFeet && sheWalked
abbrev mustYield (motherWants isHerHonor : Bool) : Bool := motherWants && isHerHonor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 0).take 4 = ["אִמּוֹ", "שֶׁל", "רִבִּי", "טַרְפוֹן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 63).take 4 = ["אִמּוֹ", "שֶׁל", "רִבִּי", "יִשְׁמָעֵאל"]) else
  false

theorem textualCase (h w : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 12).take 5 = ["וְהִנִּיחַ", "שְׁתֵּי", "יָדָיו", "תַּחַת", "פַּרְסוֹתֶיהָ"]) ∧
    (servedHer h w = true ↔ h = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

theorem consequence (w h : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 73).take 3 = ["גְּעוּרוּ", "בְיִשְׁמָעֵאל", "בְּנִי"]) ∧
    (mustYield w h = true ↔ w = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases h <;> decide

end Talmud.MothersOfTarfonAndYishmael
