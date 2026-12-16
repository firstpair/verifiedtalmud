import VerifiedTalmud.Catalog
/-! 8:11:4. The same three words describe the effect of both the family deposit and the deposit with the husband. The closing description replaces easy with difficult while retaining the same words for divorce in his eyes. -/
namespace Talmud.WhereTheKetubahWasKept
open Catalog

def words : List String := ["בָּרִאשׁוֹנָה", "הָיְתָה", "מוּנַחַת", "כְּתוּבָּתָהּ", "אֶצֶל", "אֲבוֹתֶיהָ", "וְהָיְתָה", "קַלָּה", "בְעֵינָיו", "לְגָרְשָׁהּ.", "וְחָזְרוּ", "וְהִתְקִינוּ", "שֶׁתְּהֵא", "כְּתוּבָּתָהּ", "אֶצֶל", "בַּעֲלָהּ.", "אַף", "עַל", "פִּי", "כֵן", "הָיְתָה", "קַלָּה", "בְעֵינָיו", "לְגָרְשָׁהּ.", "וְחָזְרוּ", "וְהִתְקִינוּ", "שֶׁיְּהֵא", "אָדָם", "לוֹקֵחַ", "בִּכְתוּבַּת", "אִשְׁתּוֹ", "כּוֹסוֹת", "וּקְעָרוֹת", "וְתַמְחוּיִים.", "הָדָא", "הִיא", "דְתַנִּינָן.", "לֹא", "יֹאמַר", "לָהּ", "הֲרֵי", "כְתוּבָּתֵיךְ", "מוּנַחַת", "עַל", "הַשּׁוּלְחָן.", "אֶלָּא", "כָל", "נְכָסָיו", "אַחֲרָאִין", "לִכְתוּבָּתָהּ.", "חָזְרוּ", "וְהִתְקִינוּ", "שֶׁיְּהֵא", "אָדָם", "נוֹשֵׂא", "וְנוֹתֵן", "בִּכְתוּבַּת", "אִשְׁתּוֹ.", "שֶׁמִּתּוֹךְ", "שֶׁאָדָם", "נוֹשֵׂא", "וְנוֹתֵן", "בִּכְתוּבַּת", "אִשְׁתּוֹ", "וְהוּא", "מְאַבְּדָהּ", "הִיא", "קָשָׁה", "בְעֵינָיו", "לְגָרְשָׁהּ."]

abbrev assessment382 (n : Nat) := (words.drop n).take 3

theorem textualCase  :
    ((words.drop 4).take 6 = ["אֶצֶל", "אֲבוֹתֶיהָ", "וְהָיְתָה", "קַלָּה", "בְעֵינָיו", "לְגָרְשָׁהּ."] ∧
     (words.drop 14).take 10 = ["אֶצֶל", "בַּעֲלָהּ.", "אַף", "עַל", "פִּי", "כֵן", "הָיְתָה", "קַלָּה", "בְעֵינָיו", "לְגָרְשָׁהּ."]) ∧
    (assessment382 7 = assessment382 21 ∧ (assessment382 21).head? = some "קַלָּה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 64).take 6 = ["וְהוּא", "מְאַבְּדָהּ", "הִיא", "קָשָׁה", "בְעֵינָיו", "לְגָרְשָׁהּ."]) ∧
    ((assessment382 21).drop 1 = (assessment382 67).drop 1 ∧ (assessment382 67).head? = some "קָשָׁה") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhereTheKetubahWasKept
