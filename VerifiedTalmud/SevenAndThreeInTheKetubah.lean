import VerifiedTalmud.Catalog
/-! 5:8:2. Before any cap applies, three periods of the seven-unit reduction equal seven periods of the three-unit increase. All equal amounts require the same ratio of periods. If a count of actual duties gives zero, it cannot reproduce the stated three-unit increase for any positive number of periods. The text raises this counterexample before citing Rabbi Yoḥanan. -/
namespace Talmud.SevenAndThreeInTheKetubah
open Catalog

def words : List String := ["הלכה:", "עַד", "אֵימָתַי", "הוּא", "פוֹחֵת", "עַד", "כְּנֶגֶד", "כְּתוּבָּתָהּ", "כול׳.", "הָכָא", "אַתָּ", "מַר", "שִׁבְעָה.", "וְהָכָא", "אַתָּ", "מַר", "שְׁלֹשָׁה.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּרִבִּי", "חֲנִינָא.", "הִיא", "עַל", "יְדֵי", "שֶׁהִיא", "חַיֶיבֶת", "לוֹ", "שֶׁבַע", "הוּא", "פוֹחֵת", "מִמֶּנָּה", "שִׁבְעָה.", "וְהוּא", "עַל", "יְדֵי", "שֶׁהוּא", "חַיָיב", "לָהּ", "שְׁלֹשָׁה", "הוּא", "מוֹסִיף", "לָהּ", "שְׁלֹשָׁה.", "הַגַּע", "עַצְמָךְ", "שֶׁהִכְנִיסָה", "לוֹ", "עֲבָדִים", "הֲרֵי", "אֵינָהּ", "חַיֶיבֶת", "לוֹ", "כְּלוּם.", "הַגַּע", "עַצְמָךְ", "שֶׁהִתְנָה", "עִמָּהּ", "לֹא", "שְׁאֵר", "וְלֹא", "כְסוּת", "וְלֹא", "עוֹנָה", "הֲרֵי", "אֵינוֹ", "חַיָיב", "לָהּ", "כְּלוּם.", "מַאי", "כְדוֹן.", "כֵּיי", "דָּמַר", "רִבִּי", "יוֹחָנָן.", "צַעֲרוֹ", "שֶׁלָּאִישׁ", "מְרוּבֶּה", "יוֹתֵר", "מִן", "הָאִשָּׁה.", "הָדָא", "הוּא", "דִכְתִיב", "וִיהִי", "כִּי", "הֵצִיקָה", "לּוֹ", "בִדְבָרֶיהָ", "כָּל", "הַיָּמִים", "וַתְּאַלְצֵהוּ.", "מָהוּ", "וַתְּאַלְצֵהוּ.", "אָמַר", "רִבִּי", "יִצְחָק", "בַּר", "לָעְזָר.", "שֶׁהָיְתָה", "שׁוֹמֶטֶת", "עַצְמָהּ", "מִתַּחְתָּיו.", "וְתִּקְצַר", "נַפְשׁוֹ", "לָמוּת.", "הוּא", "קָצְרָה", "נַפְשׁוֹ", "לָמוּת", "וְהִיא", "לֹא", "קָצְרָה", "נַפְשׁוֹ", "לָמוּת.", "וְיֵשׁ", "אוֹמְרִים.", "שֶׁהָיְתָה", "עוֹשָׂה", "צוֹרְכָהּ", "בָּאֲחֵרִים.", "כָּל", "שֶׁכֵּן", "דְּתָבַע.", "דְּאָמַר", "רִבִּי", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "נַחְמָן.", "הָאֶבֶר", "הַזֶּה", "שֶׁבָּאָדָם", "הַרְעִיבָתוֹ", "הִשְׂבֵּיעָתוֹ.", "הִשְׂבֵּיעָתוֹ", "הַרְעִיבָתוֹ."]

def reduction (weeks : Nat) := 7 * weeks
def increase (weeks : Nat) := 3 * weeks

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 18).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּרִבִּי", "חֲנִינָא."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 73).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 11 = ["הִיא", "עַל", "יְדֵי", "שֶׁהִיא", "חַיֶיבֶת", "לוֹ", "שֶׁבַע", "הוּא", "פוֹחֵת", "מִמֶּנָּה", "שִׁבְעָה."] ∧
     (words.drop 33).take 11 = ["וְהוּא", "עַל", "יְדֵי", "שֶׁהוּא", "חַיָיב", "לָהּ", "שְׁלֹשָׁה", "הוּא", "מוֹסִיף", "לָהּ", "שְׁלֹשָׁה."]) ∧
    (reduction a = increase b ↔ 7*a = 3*b ∧ a%3 = 0 ∧ b%7 = 0) := by
  refine ⟨by decide, ?_⟩
  unfold reduction increase
  omega

theorem consequence (d n : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 8 = ["הָכָא", "אַתָּ", "מַר", "שִׁבְעָה.", "וְהָכָא", "אַתָּ", "מַר", "שְׁלֹשָׁה."] ∧
     (words.drop 54).take 15 = ["הַגַּע", "עַצְמָךְ", "שֶׁהִתְנָה", "עִמָּהּ", "לֹא", "שְׁאֵר", "וְלֹא", "כְסוּת", "וְלֹא", "עוֹנָה", "הֲרֵי", "אֵינוֹ", "חַיָיב", "לָהּ", "כְּלוּם."]) ∧
    (d = 0 → 0 < n → d < increase n) := by
  refine ⟨by decide, ?_⟩
  unfold increase
  omega

end Talmud.SevenAndThreeInTheKetubah
