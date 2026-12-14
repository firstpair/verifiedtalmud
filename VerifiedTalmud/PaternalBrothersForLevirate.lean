import VerifiedTalmud.Catalog
/-! 1:1:7–9. The flags mark brothers by the same father and brothers alive at the same time. Rabbi Zeura of the Jerusalem Talmud is taken as Rabbi Zeira. The analogy again restricts the case to paternal brothers. -/
namespace Talmud.PaternalBrothersForLevirate
open Catalog

def paragraph7 : List String := ["כְּתִיב", "עֶרוַת", "אֵשֶׁת", "אָחִיךָ", "לֹא", "תְגַלֵּה.", "מַשְׁמַע", "הוּא", "בֵין", "אֵשֶׁת", "אָחִיו", "מֵאָבִיו", "בֵּין", "אֵשֶׁת", "אָחִיו", "מֵאִמּוֹ.", "בֵּין", "אֵשֶׁת", "אָחִיו", "שֶׁהָיָה", "בְעוֹלָמוֹ", "בֵּין", "אֵשֶׁת", "אָחִיו", "שֶׁלֹּא", "הָיָה", "בְעוֹלָמוֹ.", "בֵּין", "לְחַיִּים", "בֶּין", "לְאַחַר", "מִיתָה.", "בֵּין", "שֶׁיֵּשׁ", "לוֹ", "בָנִים", "בִּין", "שֶׁאֵין", "לוֹ", "בָנִים.", "הוּתְּרָה", "מִכְּלָלָהּ", "עַל", "יְדֵי", "יִיבּוּם.", "יָכוֹל", "לְכָל", "דָּבָר.", "נֶאֱמַר", "כָּאן", "כִּי", "יֵשְׁבוּ", "אַחִים", "יַחְדָּיו.", "וְנֶאֱמַר", "לְהַלָּן", "שְׁנֵים", "עָשָׂר", "עֲבָדֶיךָ", "אַחִים", "אֲנַחְנוּ.", "מַה", "אַחִים", "שֶׁנֶּאֱמַר", "לְהַלָּן", "בְּאַחִים", "מִן", "הָאַב", "הַכָּתוּב", "מְדַבֶּר.", "אַף", "אַחִים", "שֶׁנֶּאֱמַר", "כָּאן", "בְּאַחִים", "מִן", "הָאַב."]
def paragraph8 : List String := ["יַחדָּיו.", "פְּרָט", "לְאֵשֶׁת", "אָחִיו", "שֶׁלֹּא", "הָיָה", "בְעוֹלָמוֹ.", "וּמֵת", "אֶחָד", "מֵהֶן.", "הֵן", "בַּחַיִּים.", "אֲפִילוּ", "גֵּירְשָׁהּ", "וּמֶת", "זוּ", "פְטוּרָה.", "וּבֵן", "אֵין", "לוֹ.", "הָא", "אִם", "יֵשׁ", "לוֹ", "בֵן", "פְּטוּרָה."]
def paragraph9 : List String := ["כְּתִיב", "כִּי", "אֶת", "כָּל", "אֲשֶׁר", "יַעֲשֶׂה", "מִכֹּל", "הַתּוֹעֵבוֹת", "הָאֶל", "וְנִכְרָת.", "וַהֲלֹא", "אֵשֶׁת", "אָחִיו", "בִּכְלָל", "כָּל", "הָעֲרָיוֹת", "הַוָות", "וְהוּתְּרָה", "מִכְּלָלָהּ", "עַל", "יְדֵי", "יִיבּוּם.", "יָכוֹל", "אַף", "שְׁאָר", "כָּל", "הָעֲרָיוֹת", "הוּתְּרוּ", "מִכְּלָלָן", "עַל", "יְדֵי", "יִיבּוּם.", "רִבִּי", "זְעוּרָה", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "עָלֶיהָ", "עָלֶיהָ.", "יִבָמָהּ", "יָבֹא", "עָלֶיהָ.", "מַה", "עָלֶיהָ", "שֶׁנֶּאֱמַר", "לְהַלָּן", "בַּאַחִים", "מִן", "הָאַב", "הַכָּתוּב", "מְדַבֵּר.", "אַף", "עָלֶיהָ", "שֶׁנֶּאֱמַר", "כָּאן", "בַּאַחִים", "מִן", "הָאַב", "הַכָּתוּב", "מְדַבֵּר."]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev levirate (paternal coexisted : Bool) := paternal && coexisted
abbrev inNameOf (p : Person) : Option Person := if p = «rav-zera» then some «rabbi-yose-b-chanina» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 135).take 2 = ["רִבִּי", "זְעוּרָה"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 139).take 3 = ["יוֹסֵי", "בֶּן", "חֲנִינָה."]) else
  false

theorem textualCase (p c : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 70).take 7 = ["אַף", "אַחִים", "שֶׁנֶּאֱמַר", "כָּאן", "בְּאַחִים", "מִן", "הָאַב."] ∧
     (words.drop 78).take 6 = ["פְּרָט", "לְאֵשֶׁת", "אָחִיו", "שֶׁלֹּא", "הָיָה", "בְעוֹלָמוֹ."]) ∧
    (levirate p c = true ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 142).take 2 = ["עָלֶיהָ", "עָלֶיהָ."]) ∧
    (inNameOf «rav-zera» = some «rabbi-yose-b-chanina» ∧ levirate false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaternalBrothersForLevirate
