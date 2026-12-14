import VerifiedTalmud.Catalog
/-! 2:1:10–12. Two states of the eater and two of the food are multiplied. A true flag marks teruma, as opposed to the ordinary meat of the verse. -/
namespace Talmud.TerumaEatersCases
open Catalog

def paragraph10 : List String := ["כַּהֲנָא", "שָׁאַל", "לְרִבִּי", "זְעִירָא.", "זָר", "שֶׁאָכַל", "תְּרוּמָה.", "אָמַר", "לֵיהּ", "בָּעֲוֹן", "מִיתָה.", "מִן", "דְּצָלִי", "אָמַר", "לֵיהּ", "אֲנִי", "יי", "הִפְסִיק", "הָעִנְיָין.", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "זָר", "שֶׁאָכַל", "תְּרוּמָה", "בָּעֲוֹן", "מִיתָה.", "מַתְנִיתָא", "מְסַיְיעָא", "לְרִבִּי", "יוֹחָנָן.", "אוֹכְלֵי", "תְרוּמָה", "בְזָדוֹן.", "טָהוֹר", "שֶׁאָכַל", "טָהוֹר.", "וְטָמֵא", "שֶׁאָכַל", "טָמֵא.", "וְטָהוֹר", "שֶׁאָכַל", "טָמֵא.", "וְטָמֵא", "שֶׁאָכַל", "טָהוֹר.", "בָּעֲוֹן", "מִיתָה.", "אוֹכְלֵי", "תְרוּמָה", "בַכֹּהֲנִים.", "טָהוֹר", "שֶׁאָכַל", "טָהוֹר", "כְּמִצְוָותוֹ.", "טָהוֹר", "שֶׁאָכַל", "טָמֵא", "בַּעֲשֵׂה.", "טָמֵא", "שֶׁאָכַל", "טָהוֹר", "וְטָמֵא", "שֶׁאָכַל", "טָמֵא", "בְּלֹא", "תַעֲשֶׂה.", "מַה", "חֲמִית", "מֵימַר", "טָהוֹר", "שֶׁאָכַל", "טָמֵא", "בַּעֲשֵׂה.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל", "וְאַחַר", "יֹאכַל", "מִן", "הַקֳּדָשִים.", "מִן", "הַטְּהוֹרִין", "וְלֹא", "מִן", "הַטְּמֵאִין.", "כָּל", "לֹא", "תַעֲשֶׂה", "שֶׁהוּא", "בָא", "מִכֹּחַ", "עֲשֵׂה", "עֲשֵׂה", "הוּא."]
def paragraph11 : List String := ["אָמַר", "רִבִּי", "אֲבִינָא.", "מְמַשְׁמַע", "שֶׁנֶּאֱמַר", "כָּל", "אֲשֶׁר", "לוֹ", "סְנַפִּיר", "וְקַשְׂקֶשֶׂת", "תֹּאכֵלוּ", "אֵין", "אָנוּ", "יוֹדְעִין", "וְכָל", "אֲשֶׁר", "אֵין", "לוֹ", "סְנַפִּיר", "וְקַשְׂקֶשֶׂת", "לֹא", "תֹאכֵלוּ.", "לִיתֵּן", "עֲשֵׂה", "וְלֹא", "תַעֲשֶׂה", "עַל", "הַטְּמֵאִים.", "בְּגִין", "דִּכְתִיב.", "הָא", "אִילּוּ", "לֹא", "הֲוָה", "כְתִיב", "עֲשֵׂה", "הוּא.", "הֲוֵי", "כָּל", "לֹא", "תַעֲשֶׂה", "שֶׁהוּא", "בָא", "מִכֹּחַ", "עֲשֵׂה", "עֲשֵׂה", "הוּא."]
def paragraph12 : List String := ["רִבִּי", "יָסָא", "שָׁמַע", "לָהּ", "מַן", "הָכָא", "הַטָּמֵא", "וְהַטָּהוֹר", "יַחְדָּו", "יֹאכֲלֶנּוּ.", "כָּאן", "הַטָּמֵא", "וְהַטָּהוֹר", "אוֹכְלִין", "בִּקְעָרָה", "אַחַת.", "בִּתְרוּמָה", "אֵין", "הַטָּמֵא", "וְהַטָּהוֹר", "אוֹכְלִין", "בִּקְעָרָה", "אַחַת.", "בְּקֳדָשִׁים.", "אָמַר", "רִבִּי", "יוֹחָנָן", "בַּר", "מַרְיָא", "אִין", "בְּגִין", "קֳדָשִׁים", "כְּבָר", "כְּתִיב", "וְהַבָּשָׂר", "אֲשֶׁר", "יִגַּע", "בְּכָל", "טָמֵא", "לֹא", "יֵאָכֵל."]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev combos (eaters foods : Nat) := eaters * foods
abbrev shareBowl (teruma : Bool) := !teruma

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 1 = ["זְעִירָא."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 1 = ["יוֹחָנָן"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 78).take 3 = ["בָּא", "בַּר", "מָמָל"]) else
  if p = «rabbi-avina» then decide ((words.drop 101).take 1 = ["אֲבִינָא."]) else
  if p = «rabbi-assi» then decide ((words.drop 147).take 1 = ["יָסָא"]) else
  false

theorem textualCase (e f : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-avina» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 36).take 12 = ["טָהוֹר", "שֶׁאָכַל", "טָהוֹר.", "וְטָמֵא", "שֶׁאָכַל", "טָמֵא.", "וְטָהוֹר", "שֶׁאָכַל", "טָמֵא.", "וְטָמֵא", "שֶׁאָכַל", "טָהוֹר."]) ∧
    (e = 2 → f = 2 → combos e f = 4) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2; subst h1 h2; rfl

theorem consequence (t : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-avina» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 90).take 9 = ["כָּל", "לֹא", "תַעֲשֶׂה", "שֶׁהוּא", "בָא", "מִכֹּחַ", "עֲשֵׂה", "עֲשֵׂה", "הוּא."] ∧
     (words.drop 162).take 7 = ["בִּתְרוּמָה", "אֵין", "הַטָּמֵא", "וְהַטָּהוֹר", "אוֹכְלִין", "בִּקְעָרָה", "אַחַת."]) ∧
    (shareBowl t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TerumaEatersCases
