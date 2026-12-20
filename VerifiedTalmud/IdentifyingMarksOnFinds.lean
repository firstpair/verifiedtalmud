import VerifiedTalmud.Catalog
import VerifiedTalmud.RecoverableFind
/-! 2:1:1, 2:1:3, 2:1:4. Use Yoḥanan’s report from Shimon ben Yehotzadak as a preliminary test. Complete inaccessibility defeats this test for both attributions, without classifying every scattered item as inaccessible. Use only the two categories of tied produce in this teaching and assume no further distinguishing mark. Mark the small Bostra cakes by origin and the cuts or strings by the special additional item. Either mark distinguishes the find from the ordinary listing. -/
namespace Talmud.IdentifyingMarksOnFinds
open Catalog

def paragraph1 : List String := ["משנה:", "אֵילּוּ", "מְצִיאוֹת", "שֶׁלּוֹ", "וְאֵילּוּ", "חַיָיב", "לְהַכְרִיז.", "אֵילּוּ", "מְצִיאוֹת", "שֶׁלּוֹ", "מָצָא", "פֵירוֹת", "מְפוּזָּרִין", "מָעוֹת", "מְפוּזָּרוֹת", "כְּרִיכוֹת", "בִּרְשׁוּת", "הָרַבִּים", "וְעִיגּוּלֵי", "דְבֵילָה", "כִּכָּרוֹת", "שֶׁל", "נַחְתּוֹם", "מַחֲרוֹזוֹת", "שֶׁל", "דָּגִים", "וַחֲתִיכוֹת", "שֶׁל", "בָּשָׂר", "וְגִיזֵּי", "צֶמֶר", "הַבָּאוֹת", "מִמְּדִינָתָן", "וַאֲנִיצֵי", "פִשְׁתָּן", "וּלְשׁוֹנוֹת", "שֶׁל", "אַרְגָּמָן", "הֲרֵי", "אֵילּוּ", "שֶׁלּוֹ."]
def paragraph3 : List String := ["תַּנֵּי.", "מָצָא", "כְּרִיכוֹת", "בִּרְשׁוּת", "הָרַבִּים", "אֵינוֹ", "חַיָיב", "לְהַכְרִיז.", "בִּרְשׁוּת", "הַיָּחִיד", "חַיָיב", "לְהַכְרִיז.", "אֲלוּמּוֹת", "בֵּין", "בִּרְשׁוּת", "הָרַבִּים", "בֵּין", "בִּרְשׁוּת", "הַיָּחִיד", "חַיָיב", "לְהַכְרִיז."]
def paragraph4 : List String := ["עִיגּוּלֵי", "דְבֵילָה.", "הָדָא", "דְתֵימַר", "בְּאִילֵּין", "עִיגּוּלַיָיא", "רַבְרְבַיָּא.", "בְּרַם", "בְּאִילֵּין", "זְעִירַיָיא", "דְּאַתְיָין", "מִבָּצְרָה", "חַיָיב", "לְהַכְרִיז", "מִשּׁוּם", "סֵימָנֵי", "מָקוֹם.", "חֲתִיכוֹת", "שֶׁלְּבָשָׂר", "וּבְתוֹכָן", "כִּכָּר", "אַחַת", "אוֹ", "כוּלְיָה", "אַחַת", "חַיָיב", "לְהַכְרִיז.", "מַחֲרוֹזוֹת", "שֶׁלְּדָגִים", "וּבְתוֹכָן", "יָרָק", "אֶחָד", "אוֹ", "לָכִיס", "אֶחָד", "חַיָיב", "לְהַכְרִיז."]
def context2s1p2 : List String := ["הלכה:", "אֵילּוּ", "מְצִיאוֹת", "שֶׁלּוֹ", "כול׳.", "מְנַיִין", "לְיִיאוּשׁ", "בְּעָלִין", "מִן", "הַתּוֹרָה.", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יְהוֹצָדָק.", "כֵּן", "תַּעֲשֶׂה", "לַחֲמוֹרוֹ", "וגו׳.", "אֶת", "שֶׁאָבוּד", "לוֹ", "וּמָצוּי", "לָךְ", "אַתְּ", "חַיָיב", "לְהַכְרִיז.", "וְאֶת", "שֶׁאֵינוֹ", "אָבוּד", "לוֹ", "וּמָצוּי", "לָךְ", "אֵין", "אַתְּ", "חַיָיב", "לְהַכְרִיז.", "יָצָא", "יִיאוּשׁ", "בְּעָלִים", "שֶׁאָבוּד", "מִמֶּנּוּ", "וּמִכָּל", "אָדָם."]
def words : List String := paragraph1 ++ paragraph3 ++ paragraph4

def announce (sheaf privateGround : Bool) := sheaf || privateGround
def mark (smallBostra unusualAddition : Bool) := smallBostra || unusualAddition

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context2s1p2.drop 10).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((context2s1p2.drop 12).take 5 = ["בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יְהוֹצָדָק."]) else
  false

theorem threshold (lost available : Prop) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 1).take 6 = ["אֵילּוּ", "מְצִיאוֹת", "שֶׁלּוֹ", "וְאֵילּוּ", "חַיָיב", "לְהַכְרִיז."] ∧
     (words.drop 11).take 4 = ["פֵירוֹת", "מְפוּזָּרִין", "מָעוֹת", "מְפוּזָּרוֹת"]) ∧
    (¬ RecoverableFind.test «rabbi-yochanan-b-napacha» lost False ∧ (RecoverableFind.test «rabbi-shimon-b-yehotsadak» lost available ↔ lost ∧ available)) := by
  refine ⟨by decide, ?_⟩
  simp [RecoverableFind.test]

theorem bundleAndSheaf (s : Bool) :
    ((words.drop 42).take 7 = ["מָצָא", "כְּרִיכוֹת", "בִּרְשׁוּת", "הָרַבִּים", "אֵינוֹ", "חַיָיב", "לְהַכְרִיז."] ∧
     (words.drop 53).take 9 = ["אֲלוּמּוֹת", "בֵּין", "בִּרְשׁוּת", "הָרַבִּים", "בֵּין", "בִּרְשׁוּת", "הַיָּחִיד", "חַיָיב", "לְהַכְרִיז."]) ∧
    (announce s false ≠ announce s true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem localOrMixed (b a : Bool) :
    ((words.drop 71).take 8 = ["זְעִירַיָיא", "דְּאַתְיָין", "מִבָּצְרָה", "חַיָיב", "לְהַכְרִיז", "מִשּׁוּם", "סֵימָנֵי", "מָקוֹם."] ∧
     (words.drop 79).take 5 = ["חֲתִיכוֹת", "שֶׁלְּבָשָׂר", "וּבְתוֹכָן", "כִּכָּר", "אַחַת"] ∧
     (words.drop 89).take 5 = ["מַחֲרוֹזוֹת", "שֶׁלְּדָגִים", "וּבְתוֹכָן", "יָרָק", "אֶחָד"]) ∧
    (mark b a = false ↔ b = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.IdentifyingMarksOnFinds
