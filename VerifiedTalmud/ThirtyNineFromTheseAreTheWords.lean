import VerifiedTalmud.Catalog
/-! 7:2:4. Alef is one, lamed thirty and he five; “word” adds one and “words” two. Rabbi Ḥanina of Sepphoris, who reports it, has no catalog entry. They read the last letter as ḥet, eight, since expounders do not refrain from exchanging he and ḥet. -/
namespace Talmud.ThirtyNineFromTheseAreTheWords
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָא.", "זֶה", "הַדָּבָר", "אֵין", "כָּתוּב", "כָּאן.", "אֶלָּא", "אֵלֶּה", "הַדְּבָרִים.", "דָּבָר", "דִּבְרֵי", "דְּבָרִים.", "מִיכָּן", "לָאָבוֹת", "וּלְתוֹלְדוֹת.", "רִבִּי", "חֲנִינָא", "דְצִיפּוֹרִין", "בְשֵׁם", "רִבִּי", "אַבָּהוּ.", "אל״ף", "חַד.", "למ״ד", "תַּלְתִּין.", "הֵ״א", "חֲמִשָּׁה.", "דָּבָר", "חַד.", "וְדְּבָרִים", "תְּרֵיי.", "מִיכָּן", "לְאַרְבָּעִים", "חָסֵר", "אַחַת", "מְלָאכוֹת", "שֶׁכְּתוּבוֹת", "בַּתּוֹרָה.", "רַבָּנִן", "דְּקַיסָרִין", "אָמְרִין.", "מִן", "אַתְרָהּ", "לָא", "חָסְרָה", "כְלוּם.", "א׳", "חַד.", "ל׳", "תַּלְתִּין.", "ח׳", "תְּמַנְיָא.", "לֹא", "מִתְמַנְעִין", "רַבָּנִן", "דָּרְשִׁין", "בֵּין", "ה״א", "לְחי״ת."]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 2).take 3 = ["יוֹסֵי", "בֶּן", "חֲנִינָא."]) else
  if p = «rabbi-abahu» then decide ((words.drop 22).take 3 = ["בְשֵׁם", "רִבִּי", "אַבָּהוּ."]) else
  false

theorem textualCase (a l h d ds : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 35).take 7 = ["מִיכָּן", "לְאַרְבָּעִים", "חָסֵר", "אַחַת", "מְלָאכוֹת", "שֶׁכְּתוּבוֹת", "בַּתּוֹרָה."]) ∧
    (a = 1 → l = 30 → h = 5 → d = 1 → ds = 2 → a + l + h + d + ds = 39) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a l h : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 42).take 3 = ["רַבָּנִן", "דְּקַיסָרִין", "אָמְרִין."]) ∧
    (a = 1 → l = 30 → h = 8 → a + l + h = 39) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThirtyNineFromTheseAreTheWords
