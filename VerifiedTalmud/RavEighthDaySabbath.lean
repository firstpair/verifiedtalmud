import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:5:2. Number absolute dates from zero, with residue six for Sabbath. The first date counts as day one. For the Sabbath start suggested by the report of recent news, the preceding Friday of day eight is day seven. -/
namespace Talmud.RavEighthDaySabbath
open Catalog

def words : List String := ["הלכה:", "גְּזֵירַת", "שִׁבְעָה.", "סַנְדָּל", "וְסַפָּן.", "גְּזֵירַת", "שְׁלֹשִׁים.", "אִיחוּי", "וְגִיהוּץ", "וְתִגְלַחַת.", "אֵי", "זֶהוּ", "גִיהוּץ.", "כְּלֵי", "צֶמֶר", "מְגוּהֲצִין", "חֲדָשִׁים.", "וּכְלֵי", "פִשְׁתָּן", "מְגוּהֲצִין", "לְבָנִים.", "רִבִּי", "חֶלְבּוֹ", "רַב", "חוּנָה", "בְשֵׁם", "רַב.", "חָל", "יוֹם", "שְׁמִינִי", "שֶׁלּוֹ", "לִהְיוֹת", "בַּשַּׁבָּת", "מְגַלֵּחַ", "עֶרֶב", "שַׁבָּת.", "הֵיךְ", "אֶיפְשַׁר.", "תִּיפְתָּר", "שֶׁגְּרָרַתּוֹ", "חַיָּה", "וְנִתְיָיאֲשׁוּ", "מִלְּבַקֵּשׁ.", "וְתַנֵּי", "כֵן.", "הֲרֵי", "מִי", "שֶׁגְּרָרַתּוֹ", "חַיָּה.", "מֵאֵימָתַי", "מוֹנִין", "לוֹ.", "מִשֶּׁנִּתְיָיאֲשׁוּ", "מִלְּבַקֵּשׁ.", "מְצָאוּהוּ", "אֵיבָרִים", "אֵיבָרִים.", "מוֹנִין", "לוֹ", "מִשֶּׁיִּמָּצֵא", "רֹאשׁוֹ", "וְרוּבּוֹ.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "הַשִּׁזְרָה", "וְהַגּוּלְגּוֹלֶת", "רוּבּוֹ.", "אָמַר", "רִבִּי", "אָבוּן.", "תִּיפְתָּר", "שֶׁנִּסְתַּם", "הַגּוֹלֵל", "עֶרֶב", "שַׁבָּת", "עִם", "חֲשֵׁיכָה.", "הֵיךְ", "אֶיפְשַׁר.", "אָמַר", "רִבִּי", "אָחָא.", "תִּיפְתָּר", "שֶׁסְּתָמוֹ", "גוֹי.", "אִית", "דְּבָעֵי", "מֵימַר", "שֶׁבָּאָת", "לוֹ", "שְׁמוּעָה", "קֵרוֹבָה", "בַשַּׁבָּת."]

def eighth (start : Nat) := start + 7

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 26).take 1 = ["רַב."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 21).take 2 = ["רִבִּי", "חֶלְבּוֹ"]) else
  if p = «rav-huna» then decide ((words.drop 23).take 2 = ["רַב", "חוּנָה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 62).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  if p = «rabbi-avin-unspecified» then decide ((words.drop 69).take 2 = ["רִבִּי", "אָבוּן."]) else
  if p = «rav-aha» then decide ((words.drop 81).take 2 = ["רִבִּי", "אָחָא."]) else
  false

theorem textualCase (start : Nat) :
    (participant «rabbi-helbo» = true ∧
     participant «rav-huna» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-avin-unspecified» = true ∧
     participant «rav-aha» = true) ∧
    ((inPassage «rav» = true ∧
     (words.drop 27).take 6 = ["חָל", "יוֹם", "שְׁמִינִי", "שֶׁלּוֹ", "לִהְיוֹת", "בַּשַּׁבָּת"] ∧
     (words.drop 36).take 2 = ["הֵיךְ", "אֶיפְשַׁר."]) ∧
    (eighth start % 7 = 6 ↔ start % 7 = 6)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold eighth
  omega

theorem consequence (start : Nat) :
    (participant «rabbi-helbo» = true ∧
     participant «rav-huna» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-avin-unspecified» = true ∧
     participant «rav-aha» = true) ∧
    ((inPassage «rav» = true ∧
     (words.drop 33).take 3 = ["מְגַלֵּחַ", "עֶרֶב", "שַׁבָּת."] ∧
     (words.drop 89).take 5 = ["שֶׁבָּאָת", "לוֹ", "שְׁמוּעָה", "קֵרוֹבָה", "בַשַּׁבָּת."]) ∧
    (start % 7 = 6 → (eighth start - 1 = start + 6 ∧ (eighth start - 1) % 7 = 5))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold eighth
  omega

end Talmud.RavEighthDaySabbath
