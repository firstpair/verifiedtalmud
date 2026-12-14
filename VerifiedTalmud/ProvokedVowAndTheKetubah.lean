import VerifiedTalmud.Catalog
/-! 7:2:2. On the view that he put his finger between her teeth he is at fault. The first flag marks his fault, the second that he provoked the vow. If he provoked her into vowing, he pays the ketubah even on the view that blames her. -/
namespace Talmud.ProvokedVowAndTheKetubah
open Catalog

def words : List String := ["הלכה:", "הַמַּדִּיר", "אֶת", "אִשְׁתּוֹ", "כול׳.", "וְיֵשׁ", "אָדָם", "שֶׁמַּדִּיר", "אֶת", "חֲבֵירוֹ", "מֵחַיִים.", "אֶלָּא", "בְּשֶׁנָּדְרָה", "אִשָּׁה", "וְשָׁמַע", "בַּעֲלָהּ", "וְאָמַר", "לָהּ.", "אִם", "תֹּאכְלִי", "מֵחֶפֶץ", "פְּלוֹנִי", "תְּהֵא", "אֲסוּרָה", "מִנְּכָסָיו.", "אָכְלָה", "מֵאוֹתוֹ", "הַחֶפֶץ", "וּתְהֵא", "אֲסוּרָה", "מִנְּכָסָיו.", "וָהֲנֵי", "רֹאשָׁהּ", "דְּפִירְקָא.", "אֲבָל", "בְּשֶׁנָּדְרָה", "אִשְׁתּוֹ", "וְשָׁמַע", "בַּעֲלָהּ", "וְלֹא", "הֵיפֵר", "לָהּ", "וּכְמָאן", "דָּמַר.", "הוּא", "נָתַן", "אֶצְבָּעוֹ", "בֵּין", "שִׁינֶּיהָ", "יוֹצִיא", "וְיִתֵּן", "כְּתוּבָּה.", "אָמַר", "רִבִּי", "חוּנָה.", "אֲפִילוּ", "כְמָאן", "דָּמַר.", "הִיא", "נָתְנָה", "אֶצְבָּעוֹ", "בֵּין", "שִׁינֶּיהָ", "תֵּצֵא", "שֶׁלֹּא", "בִכְתוּבָּה.", "מוֹדֵי", "בְמַקְנִיטָהּ", "וְנָדְרָה."]

abbrev paysKetubah (husbandAtFault provokedHer : Bool) := husbandAtFault || provokedHer

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 52).take 3 = ["אָמַר", "רִבִּי", "חוּנָה."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rebbi-huna» = true ∧
     (words.drop 44).take 8 = ["הוּא", "נָתַן", "אֶצְבָּעוֹ", "בֵּין", "שִׁינֶּיהָ", "יוֹצִיא", "וְיִתֵּן", "כְּתוּבָּה."]) ∧
    (paysKetubah true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (f : Bool) :
    (inPassage «rebbi-huna» = true ∧
     (words.drop 66).take 3 = ["מוֹדֵי", "בְמַקְנִיטָהּ", "וְנָדְרָה."]) ∧
    (paysKetubah f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ProvokedVowAndTheKetubah
