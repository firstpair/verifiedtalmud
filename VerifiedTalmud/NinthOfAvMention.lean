import VerifiedTalmud.Catalog
/-! 2:2:12. The first flag marks an individual rather than the congregation, the second the Ninth of Av. The formula quoted is the one the paragraph supplies for the day. -/
namespace Talmud.NinthOfAvMention
open Catalog

def words : List String := ["רִבִּי", "אָחָא", "בַּר", "יִצְחָק", "בְּשֵׁם", "רִבִּי", "חוֹנָה", "רוּבָה", "דְצִיפּוֹרִין.", "יָחִיד", "בְּתִשְׂעָה", "בְאַב", "צָרִיךְ", "לְהַזְכִּיר", "מֵעֵין", "הַמְּאוֹרָע.", "וּמָהוּ", "אוֹמֵר.", "רַחֵם", "יי", "אֱלֹהֵינוּ", "בְּרַחֲמֶיךָ", "הָרַבִּים", "וּבַחֲסָדֶיךְ", "הַנֶּאֱמָנִים", "עָלֵינוּ", "וְעַל", "יִשְׂרָאֵל", "עַמָּךְ", "וְעַל", "יְרושָׁלִַם", "עִירָךְ", "וְעַל", "צִיּוֹן", "מִשְׁכַּן", "כְּבוֹדָךְ.", "וְעַל", "הָעִיר", "הַאֲבֵילָה", "הֶהָרוּסָה", "הַשּׁוֹמֵמָה", "הַנְּתוּנָה", "בְיַד", "זָרִים", "הָרְמוּסָה", "בְכַף", "עָרִיצִים", "וִיבַלְּעוּהָ", "לֶגְיוֹנוֹת", "וִיחַלְּלוּהָ", "עוֹבְדֵי", "פְסִילִים.", "כִּי", "לְיִשְׂרָאֵל", "עַמָּךְ", "נְתַתָּהּ", "בִּאַהֲבָה", "לְנַחֲלָה", "וּלְזֶרַע", "יְשׁוּרוּן", "יְרוּשָּׁה", "הוֹרַשְׁתָּהּ.", "כִּי", "בָאֵשׁ", "הֶחֱרַבְתָּהּ", "וּבָאֵשׁ", "אַתָּה", "עָתִיד", "לִבְנוֹתָהּ.", "כָּאָמוּר", "וַאֲנִי", "אֶהְיֶה", "לָּהּ", "נְאֻם", "יי", "חוֹמַת", "אֵשׁ", "סָבִיב", "וּלְכָבוֹד", "אֶהְיֶה", "בְתוֹכָהּ."]

abbrev mustMention (_individual ninth : Bool) := ninth

def inPassage (p : Person) : Bool :=
  if p = «rebbi-aha-b-isaac» then decide ((words.drop 1).take 3 = ["אָחָא", "בַּר", "יִצְחָק"]) else
  if p = «rebbi-huna-of-sepphoris» then decide ((words.drop 6).take 3 = ["חוֹנָה", "רוּבָה", "דְצִיפּוֹרִין."]) else
  false

theorem textualCase (i n : Bool) :
    (inPassage «rebbi-aha-b-isaac» = true ∧
     inPassage «rebbi-huna-of-sepphoris» = true ∧
     (words.drop 9).take 7 = ["יָחִיד", "בְּתִשְׂעָה", "בְאַב", "צָרִיךְ", "לְהַזְכִּיר", "מֵעֵין", "הַמְּאוֹרָע."]) ∧
    (mustMention i n = mustMention (!i) n) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases n <;> decide

theorem consequence (i n : Bool) :
    (inPassage «rebbi-aha-b-isaac» = true ∧
     inPassage «rebbi-huna-of-sepphoris» = true ∧
     (words.drop 18).take 7 = ["רַחֵם", "יי", "אֱלֹהֵינוּ", "בְּרַחֲמֶיךָ", "הָרַבִּים", "וּבַחֲסָדֶיךְ", "הַנֶּאֱמָנִים"]) ∧
    (mustMention i n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases n <;> decide

end Talmud.NinthOfAvMention
