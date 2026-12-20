import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.TwoFamiliesBeforeTheAltar
import VerifiedTalmud.TheHareInTheBabylonianList
/-! 1:6:4. Compare the roles of this word in the two lists. Here it follows the expression for origin of Anubai. In Yevamot 15b it follows the family designation. Neither family name here has its letters. Compare the letters naming the office of high priest and the closing words about the altar. This agreement does not decide whether the two lists refer to the same families. -/
namespace Talmud.TwoOriginsInJerusalemYevamot
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "לָעְזָר.", "אַף", "עַל", "פִּי", "שֶׁנֶּחְלְקוּ", "בֵּית", "שַׁמַּי", "וּבֵית", "הִלֵּל", "בְּצָרוֹת", "מוֹדִין", "הָיוּ", "שֶׁאֵין", "הַוְולָד", "מַמְזֵר.", "שֶׁאֵין", "מַמְזֵר", "אֶלָּא", "מֵאִשָּׁה", "שֶׁהִיא", "אֲסוּרָה", "עָלָיו", "אִיסּוּר", "עֶרְוָה", "וְחַיָיבִין", "עָלֶיהָ", "כָרֵת.", "אָמַר", "רִבִּי", "טַרְפוֹן.", "תָּאֵב", "אֲנִי", "שֶׁיְּהֵא", "לִי", "צָרַת", "הַבַּת", "שֶׁאַשִּׂיאֵהָ", "לִכְהוּנָּה.", "שָׁאֲלוּ", "אֶת", "רִבִּי", "יְהוֹשֻׁעַ.", "בְּנֵי", "צָרַת", "הַבַּת", "מַה", "הֵן.", "אָמַר", "לָהֶן.", "הֲרֵי", "אַתֶּם", "מַכְנִיסִין", "אֶת", "רֹאשִׁי", "בֵּין", "שְׁנֵי", "הֶהָרִים", "הַגְּבוֹהִים", "בֵּין", "דִּבְרֵי", "בֵית", "שַׁמַּי", "וּבֵין", "דִּבְרֵי", "בֵית", "הִלֵּל", "בִּשְׁבִיל", "שֶׁיָּרִיצוּ", "אֶת", "מוֹחִי.", "אֲבָל", "מֵעִיד", "אֲנִי", "עַל", "מִשְׁפַּחַת", "בֵּית", "עֲנוּבַיי", "מִבֵּית", "צְבוֹעִים", "וְעַל", "מִשְׁפַּחַת", "בֵּית", "נְקִיפַי", "מִבֵּית", "קוֹשֵׁשׁ", "שֶׁהָיוּ", "בְּנֵי", "צָרוֹת.", "וְהָיוּ", "בְּנֵי", "בְנֵיהֶם", "כֹּהֲנִים", "גְּדוֹלִים", "עוֹמְדִין", "וּמַקְרִיבִין", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ."]


open TheHareInTheBabylonianList
def household := (words.drop 78).take 1
def origin := (words.drop 80).take 1
def otherHouse := (words.drop 84).take 1
def tailInBabylon := TwoFamiliesBeforeTheAltar.words.drop 27
def inBabylon := (TwoFamiliesBeforeTheAltar.words.drop 12).take 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 40).take 4 = ["שָׁאֲלוּ", "אֶת", "רִבִּי", "יְהוֹשֻׁעַ."]) else
  if p = «family-anubai» then decide ((words.drop 77).take 2 = ["בֵּית", "עֲנוּבַיי"]) else
  if p = «family-neqipai» then decide ((words.drop 83).take 2 = ["בֵּית", "נְקִיפַי"]) else
  false

theorem placeOrFamily :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «family-anubai» = true ∧
     inPassage «family-neqipai» = true ∧
     (words.drop 40).take 4 = ["שָׁאֲלוּ", "אֶת", "רִבִּי", "יְהוֹשֻׁעַ."] ∧
     (words.drop 72).take 15 = ["אֲבָל", "מֵעִיד", "אֲנִי", "עַל", "מִשְׁפַּחַת", "בֵּית", "עֲנוּבַיי", "מִבֵּית", "צְבוֹעִים", "וְעַל", "מִשְׁפַּחַת", "בֵּית", "נְקִיפַי", "מִבֵּית", "קוֹשֵׁשׁ"]) ∧
    (letters origin = letters inBabylon ∧ letters household ≠ letters origin ∧ letters otherHouse ≠ letters origin ∧ letters household ≠ letters otherHouse) := by
  refine ⟨by decide, ?_⟩
  decide

theorem commonOffice :
    (inPassage «family-anubai» = true ∧
     inPassage «family-neqipai» = true ∧
     (words.drop 87).take 13 = ["שֶׁהָיוּ", "בְּנֵי", "צָרוֹת.", "וְהָיוּ", "בְּנֵי", "בְנֵיהֶם", "כֹּהֲנִים", "גְּדוֹלִים", "עוֹמְדִין", "וּמַקְרִיבִין", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ."]) ∧
    (letters ((words.drop 93).take 2) = letters TwoFamiliesBeforeTheAltar.testimony ∧ letters (words.drop 97) = letters tailInBabylon) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoOriginsInJerusalemYevamot
