import VerifiedTalmud.Catalog
/-! 6:5:1–2. The first flag marks having left the wall of Jerusalem, the second having pushed the goat from the cliff, the third Rabbi Shimon’s view. The anonymous mishna sets it at leaving the wall; Rabbi Shimon at the pushing. At first some saw it turn white and some red, and they were ashamed. So they tied it on the rock; the flag marks the strip being tied on the rock, as in the last stage. -/
namespace Talmud.ScarletStripAndTheCliff
open Catalog

def paragraph1 : List String := ["משנה:", "וּמֶה", "הָיָה", "עוֹשֶׂה.", "חָלַק", "לָשׁוֹן", "שֶׁל", "זְהוֹרִית", "חֶצְיוֹ", "קָשַׁר", "בַּסֶּלַע", "וְחֶצְיוֹ", "קָשַׁר", "בֵּין", "שְׁתֵּי", "קַרְנָיו", "וְדוֹחֲפוֹ", "לַאֲחוֹרָיו", "מִתְגַּלְגֵּל", "וְיוֹרֵד", "לֹא", "הָיָה", "מַגִּיעַ", "לַחֲצִי", "הָהָר", "עַד", "שֶׁהוּא", "נַעֲשָׂה", "אֵבָרִים", "אֵבָרִים.", "בָּא", "וְיָשַׁב", "לוֹ", "תַּחַת", "הַסּוּכָּה", "הָאַחֲרוֹנָה", "עַד", "שֶׁתֶּחְשַׁךְ.", "מֵאֵימָתַי", "מְטַמֵּא", "בְגָדִים", "מִשֶּׁיֵּצֵא", "חוֹמַת", "יְרוּשָׁלַיִם.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "מִשְּׁעַת", "דְּחִיָיתוֹ", "לַצוּק:"]
def paragraph2 : List String := ["הלכה:", "[בָּרִאשׁוֹנָה", "הָיוּ", "קוֹשְׁרִין", "אוֹתוֹ", "בַחֲלוֹנוֹתֵיהֶן.", "וְיֵשׁ", "מֵהֶן", "שֶׁהָיָה", "מַלְבִּין", "וְיֵשׁ", "מֵהֶן", "שֶׁהָיָה", "מַאֲדִים.", "וְהָיוּ", "מִתָבַּיְישִׁין", "אֵלּוּ", "מֵאֵלּוּ.", "חָזְרוּ", "וְקָשְׁרוּ", "אוֹתוֹ", "בְפִתָחוֹ", "שֶׁל", "הֵיכָל.", "וְשָׁנִים", "שֶׁהָיָה", "מַלְבִּין", "וְיֵשׁ", "שָׁנִים", "שֶׁהָיָה", "מַאֲדִים.", "חָזְרוּ", "וְקָשְׁרוּ", "אוֹתוֹ", "בַסֶּלַע."]

def words : List String := paragraph1 ++ paragraph2
abbrev impartsImpurity (leftWall pushedFromCliff simeonView : Bool) : Bool := if simeonView then pushedFromCliff else leftWall

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 44).take 3 = ["רִבִּי", "שִׁמְעוֹן", "אוֹמֵר"]) else
  false

theorem textualCase (p w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 38).take 5 = ["מֵאֵימָתַי", "מְטַמֵּא", "בְגָדִים", "מִשֶּׁיֵּצֵא", "חוֹמַת"]) ∧
    (impartsImpurity true p false = true ∧ impartsImpurity w true true = true ∧ impartsImpurity true false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 79).take 5 = ["שֶׁהָיָה", "מַאֲדִים.", "חָזְרוּ", "וְקָשְׁרוּ", "אוֹתוֹ"]) ∧
    (impartsImpurity true false s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ScarletStripAndTheCliff
