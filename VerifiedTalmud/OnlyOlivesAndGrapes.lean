import VerifiedTalmud.Catalog
/-! 11:3:1–2. The first flag marks teruma or second tithe. The second marks olives or grapes. The baraita is reconciled with the Mishnah by fruit picked from the start for that purpose. Rabbi Lazar is taken as Rabbi Elazar ben Pedat. -/
namespace Talmud.OnlyOlivesAndGrapes
open Catalog

def paragraph1 : List String := ["משנה:", "אֵין", "עוֹשִׂין", "תְּמָרִים", "דְּבָשׁ", "וְלֹא", "תַפּוּחִין", "יַיִן", "וְלֹא", "סִתְוָונִיּוֹת", "חוֹמֶץ", "וּשְׁאָר", "כָּל", "הַפֵּירוֹת", "אֵין", "מְשַׁנִּין", "אוֹתָן", "מִבִּירְיָיתָן", "בִּתְרוּמָה", "וּבְמַעֲשֵׂר", "שֵׁנִי", "אֶלָּא", "זֵיתִים", "וַעֲנָבִים", "בִּלְבַד.", "אֵין", "סוֹפְגִין", "אַרְבָּעִים", "מִשּׁוּם", "עָרְלָה", "אֶלָּא", "עַל", "הַיּוֹצֵא", "מִן", "הַזֵּיתִים", "וּמִן", "הָעֲנָבִים.", "וְאֵין", "מְבִיאִין", "בִּכּוּרִים", "מַשְׁקִין", "אֶלָּא", "הַיּוֹצֵא", "מִן", "הַזֵּתִים", "וּמִן", "הָעֲנָבִים.", "אֵינוֹ", "מְטַמֵּא", "מִשּׁוּם", "מַשְׁקֶה", "אֶלָּא", "הַיּוֹצֵא", "מִן", "הַזֵּיתִים", "וּמִן", "הָעֲנָבִים.", "וְאֵין", "מַקְרִיבִין", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ", "אֶלָּא", "הַיּוֹצֵא", "מִן", "הַזֵּיתִים", "וּמִן", "הָעֲנָבִים.", "עוּקְצֵי", "תְאֵינִים", "וּגְרוֹגְרוֹת", "וְהַכְּלָסִים", "וְהֶחָרוּבִים", "אֲסוּרִין", "לְזָרִים."]
def paragraph2 : List String := ["הלכה:", "רִבִּי", "אִילָא", "בְשֵׁם", "רִבִּי", "לָעְזָר", "כֵּינִי", "מַתְנִיתָא", "אֵין", "מְבִיאִין", "בִּיכּוּרִים", "מַשְׁקִין", "אֶלָּא", "הַיּוֹצֵא", "מִן", "הַזֵּתִים", "וּמִן", "הָעֲנָבִים.", "וַאֲפִילוּ", "מִשֶׁזָּכוּ", "בָהֶן", "בְּעָלִים.", "וְהָתַנֵּי", "דָּרַךְ", "בִּיכּוּרִים", "מַשְׁקֶה", "לַהֲבִיאָן", "מְנַיִין", "שֶׁיָּבִיא", "תַּלְמוּד", "לוֹמַר", "תָּבִיא.", "מִשֶׁלְּקָטָן", "מִשָּׁעָה", "רִאשׁוֹנָה", "עַל", "מְנָת", "כָּךְ.", "בְּרָם", "הָכָא", "בְּשֶׁלֹּא", "לְקָטָן", "מִשָּׁעָה", "רִאשׁוֹנָה", "עַל", "מְנָת", "כֵּן."]

def words : List String := paragraph1 ++ paragraph2
abbrev mayChange (terumah oliveOrGrape : Bool) := !terumah || oliveOrGrape
abbrev liquidFirstFruits (oliveOrGrape pickedForIt : Bool) := oliveOrGrape || pickedForIt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 76).take 2 = ["רִבִּי", "אִילָא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 79).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 21).take 4 = ["אֶלָּא", "זֵיתִים", "וַעֲנָבִים", "בִּלְבַד."]) ∧
    (mayChange true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 107).take 6 = ["מִשֶׁלְּקָטָן", "מִשָּׁעָה", "רִאשׁוֹנָה", "עַל", "מְנָת", "כָּךְ."]) ∧
    (liquidFirstFruits false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.OnlyOlivesAndGrapes
