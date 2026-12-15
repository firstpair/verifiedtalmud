import VerifiedTalmud.Catalog
/-! 1:1:1. Hours after nightfall on a 12-hour night of three watches: Rebbi Eliezer the end of the first watch (4), the Sages midnight (6), Rabban Gamliel of Yavne dawn (12). Rabban Gamliel told his sons: the flag says dawn has risen; if not, they are still obliged. -/
namespace Talmud.ShemaUntilTheFirstSignOfDawn
open Catalog

def words : List String := ["משנה:", "מֵאֵימָתַי", "קוֹרִין", "אֶת", "שְׁמַע", "בָּעֲרָבִין.", "מִשָּׁעָה", "שֶׁהַכֹּהֲנִים", "נִכְנָסִין", "לוֹכַל", "בִּתְרוּמָתָן", "עַד", "סוֹף", "הָאַשְׁמוּרָה", "הָרִאשׁוֹנָה", "דִּבְרֵי", "רִבִּי", "אֱלִיעֶזֶר.", "וַחֲכָמִים", "אוֹמְרִים", "עַד", "חֲצוֹת.", "רַבָּן", "גַּמְלִיאֵל", "אוֹמֵר", "עַד", "שֶׁיַּעֲלֶה", "עַמּוּד", "הַשַּׁחַר.", "מַעֲשֵׂה", "שֶׁבָּאוּ", "בָנָיו", "מִבֵּית", "הַמִּשְׁתֶּה", "אָמְרוּ", "לוֹ", "לֹא", "קָרִינוּ", "אֶת", "שְׁמַע.", "אָמַר", "לָהֶן", "אִם", "לֹא", "עָלָה", "עַמּוּד", "הַשַּׁחַר", "חַיָיבִין", "אַתֶּם", "לִקְרוֹת.", "וְלֹא", "זוּ", "בִלְבַד", "אֶלָּא", "כָל", "שֶׁאָמְרוּ", "חֲכָמִים", "עַד", "חֲצוֹת", "מִצְוָתָן", "עַד", "שֶׁיַּעֲלֶה", "עַמּוּד", "הַשַּׁחַר.", "הֶקְטֵר", "חֲלָבִים", "וְאֵיבָרִים", "[וַאֲכִילַת", "פְּסָחִים]", "מִצְוָתָן", "עַד", "שֶׁיַּעֲלֶה", "עַמּוּד", "הַשַּׁחַר.", "כָּל", "הַנֶּאֱכָלִין", "לְיוֹם", "אֶחָד", "מִצְוָתָן", "עַד", "שֶׁיַּעֲלֶה", "עֲמוּד", "הַשַּׁחַר.", "אִם", "כֵּן", "לָמָּה", "אָמְרוּ", "חֲכָמִים", "עַד", "חֲצוֹת", "כְּדֵי", "לְהַרְחִיק", "אֶת", "הָאָדָם", "מִן", "הָעֲבֵירָה."]

abbrev shemaDeadline (p : Person) : Nat := if p = «rabbi-eliezer-b-hyrcanus» then 4 else if p = «rabban-gamliel» then 12 else 6
abbrev stillObliged (p : Person) (dawnRose : Bool) : Bool := p = «rabban-gamliel» && !dawnRose

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 2 = ["רִבִּי", "אֱלִיעֶזֶר."]) else
  if p = «rabban-gamliel» then decide ((words.drop 22).take 2 = ["רַבָּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 11).take 18 = ["עַד", "סוֹף", "הָאַשְׁמוּרָה", "הָרִאשׁוֹנָה", "דִּבְרֵי", "רִבִּי", "אֱלִיעֶזֶר.", "וַחֲכָמִים", "אוֹמְרִים", "עַד", "חֲצוֹת.", "רַבָּן", "גַּמְלִיאֵל", "אוֹמֵר", "עַד", "שֶׁיַּעֲלֶה", "עַמּוּד", "הַשַּׁחַר."]) ∧
    (shemaDeadline «rabbi-eliezer-b-hyrcanus» < 6 ∧ 6 < shemaDeadline «rabban-gamliel») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 42).take 7 = ["אִם", "לֹא", "עָלָה", "עַמּוּד", "הַשַּׁחַר", "חַיָיבִין", "אַתֶּם"]) ∧
    (stillObliged «rabban-gamliel» a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ShemaUntilTheFirstSignOfDawn
