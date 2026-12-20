import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 2:8:3. Allow exactly two assignments of the original betrothals. For each brother exactly one sister is the actual match. To cover both possible assignments without knowing which is true requires addressing both. The two brothers of the second family share one line. Preserve the prescribed precedence of release in the context of Ḥisda’s and Yose bar Abba’s reports. The conclusion concerns assignment alone and leaves the separate priesthood rulings untouched. -/
namespace Talmud.TwoSistersAndUncertainAssignments
open Catalog

def words : List String := ["מֵתוּ", "לָזֶה", "אָח", "וְלָזֶה", "אָח", "זֶה", "חוֹלֵץ", "לִשְׁתֵּיהֶן", "וְזֶה", "חוֹלֵץ", "לִשְׁתֵּיהֶן.", "בְּכָל", "אָתָר", "אַתְּ", "אָמַר.", "אֵין", "חֲלִיצָה", "אַחַר", "חֲלִיצָה.", "וְהָכָא", "אָמַר", "אָכֵין.", "כָּאן", "בְּוַודַּאי", "כָּאן", "בְּסָפֵק.", "לָזֶה", "אֶחָד", "וְלָזֶה", "שְׁנַיִם.", "הַיְּחִידִי", "חוֹלֵץ", "לִשְׁתֵּיהֶן", "וְהַשְּׁנַיִם", "אֶחָד", "חוֹלֵץ", "ואֶחָד", "מְיַיבֶּם.", "בְּכָל", "אָתָר", "אַתְּ", "אָמַר.", "כָל", "מָקוֹם", "שֶׁ(אֵין)", "אוֹמְרִים", "לוֹ.", "יַיבֵּם.", "אֵין", "אוֹמְרִים", "לוֹ.", "חֲלוֹץ.", "וְהָכָא", "אַתְּ", "אָמַר", "אָכֵין.", "כָּאן", "בְּוַודַּאי", "כָּאן", "בְּסָפֵק.", "קָדְמוּ", "וְכָנְסוּ", "אֵין", "מוֹצִיאִין", "מִיָּדָן."]
def context2s8p2 : List String := ["הלכה:", "שְׁנַיִם", "שֶׁקִידְּשׁוּ", "שְׁתֵּי", "אֲחָיוֹת", "כול׳.", "תַּנֵּי.", "אֶחָד", "יִשְׂרָאֵל", "וְאֶחָד", "כֹּהֲנִים", "כְּסֶדֶר", "הַזֶּה.", "הָדָא", "דְּאַתְּ", "אָמַר", "בְּשֶׁחָלַץ", "וְאַחַר", "כָּךְ", "יִיבֵּם.", "אֲבָל", "אִם", "יִיבֵּם", "בַּתְּחִילָּה", "אָסוּר.", "שֶׁמָּא", "יָמוּת", "אָחִיו", "וְנִמְצָא", "כְּבָא", "עַל", "אֲחוֹת", "יְבִמְתּוֹ.", "אָמַר", "רַב", "חִסְדָּא.", "הָדָא", "אָמְרָה", "הַבָּא", "עַל", "אֲחוֹת", "יְבִימְתּוֹ", "לֹא", "פְסָלָהּ", "מִן", "הַכְּהוּנָה.", "אָמַר", "רִבִּי", "יוֹסֵי", "בַּר", "בָּא.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "הַבָּא", "עַל", "אֲחוֹת", "חֲלוּצָתוֹ", "לֹא", "פְסָלָהּ", "מִן", "הַכְּהוּנָה."]


def matchFor (swapped brother : Bool) := brother != swapped
def covered (a b sister : Bool) := if sister then b else a

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context2s8p2.drop 33).take 3 = ["אָמַר", "רַב", "חִסְדָּא."]) else
  if p = «yose-bar-abba-yev» then decide ((context2s8p2.drop 46).take 5 = ["אָמַר", "רִבִּי", "יוֹסֵי", "בַּר", "בָּא."]) else
  if p = «rabbi-chiyya» then decide ((context2s8p2.drop 51).take 3 = ["תַּנֵּי", "רִבִּי", "חִיָיה."]) else
  false

theorem bothPossibilities (i a b : Bool) :
    ((words.drop 0).take 11 = ["מֵתוּ", "לָזֶה", "אָח", "וְלָזֶה", "אָח", "זֶה", "חוֹלֵץ", "לִשְׁתֵּיהֶן", "וְזֶה", "חוֹלֵץ", "לִשְׁתֵּיהֶן."] ∧
     (words.drop 15).take 4 = ["אֵין", "חֲלִיצָה", "אַחַר", "חֲלִיצָה."] ∧
     (words.drop 22).take 4 = ["כָּאן", "בְּוַודַּאי", "כָּאן", "בְּסָפֵק."]) ∧
    (matchFor true i ≠ matchFor false i ∧ (covered a b (matchFor true i) && covered a b (matchFor false i)) = (a && b)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> cases b <;> decide

theorem oppositeSides (s a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «yose-bar-abba-yev» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (context2s8p2.drop 16).take 4 = ["בְּשֶׁחָלַץ", "וְאַחַר", "כָּךְ", "יִיבֵּם."] ∧
     (words.drop 26).take 12 = ["לָזֶה", "אֶחָד", "וְלָזֶה", "שְׁנַיִם.", "הַיְּחִידִי", "חוֹלֵץ", "לִשְׁתֵּיהֶן", "וְהַשְּׁנַיִם", "אֶחָד", "חוֹלֵץ", "ואֶחָד", "מְיַיבֶּם."] ∧
     (words.drop 56).take 4 = ["כָּאן", "בְּוַודַּאי", "כָּאן", "בְּסָפֵק."]) ∧
    ((matchFor s true = !matchFor s false) ∧ (covered a b (matchFor s false) && covered a b (matchFor s true)) = (a && b)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> cases b <;> decide

end Talmud.TwoSistersAndUncertainAssignments
