import VerifiedTalmud.Catalog
/-! 6:2:2, 6:2:3. Take the cereal dishes as positive examples of the narrower usage. Model the same restriction of a class by a typical food in Yehuda’s scalded meat example. The list need not exhaust the class. Use the explicit inclusion and fish example as statements about possible preparation, leaving the preceding wording about vows separate. For the oven use a possible preparation other than bread as the witness. -/
namespace Talmud.PotPanAndOvenExpressions
open Catalog

def paragraph2 : List String := ["הלכה:", "הַנּוֹדֵר", "מִמַּעֲשֵׂה", "קְדֵירָה", "כול׳.", "אֵיזוֹ", "הִיא", "מַעֲשֵׂה", "רוֹתְחָנָהּ.", "כְּגוֹן", "חִילְקָא", "טְרַגִיס", "וְטִיסָנֵי", "סוֹלֶת", "וְאוֹרֶז", "זְרִיד", "וְעֶרְסָן."]
def paragraph3 : List String := ["מִן", "הַיּוֹרֵד", "לַקְּדֵירָה.", "אָסוּר", "בְּיוֹרֵד", "לַלֹּפַּס.", "מִן", "הַּיּוֹרֵד", "לַלֹּפַּס", "מוּתָּר", "בְּיוֹרֵד", "לַקְּדֵירָה.", "שֶׁכָּל", "הַיּוֹרֵד", "לַקְּדֵירָה", "יוֹרֵד", "לַלֹּפַּס", "וְיֵשׁ", "שֶׁיּוֹרֵד", "לַלֹּפַּס", "וְאֵינוֹ", "יוֹרֵד", "לַקְּדֵירָה.", "מַאי", "אִית", "לָךְ.", "כְּגוֹן", "החל", "מן", "נוּנְיָה.", "הַנּוֹדֵר", "מִן", "הָאָפוּי", "בַתַּנּוּר", "אֵינוֹ", "אָסוּר", "אֶלָּא", "בְפַת", "בִּלְבָד.", "מִן", "הַנַּעֲשִׂין", "בַּתַּנּוּר", "אָסוּר", "בְּכָל", "הַנַּעֲשִׂין", "בַּתַּנּוּר."]
def context6s2p1 : List String := ["משנה:", "הַנּוֹדֵר", "מִמַּעֲשֵׂה", "קְדֵירָה", "אֵינוֹ", "אָסוּר", "אֶלָּא", "מִמַּעֲשֵׂה", "רְתַחְתָּהּ.", "אָמַר", "קוֹנָם", "יוֹרֵד", "לַקְּדֵירָה", "שֶׁאֵינִי", "טוֹעֵם", "אָסוּר", "בְּכָל", "הַמִּתְבַּשְּׁלִים", "בַּקְּדֵירָה.", "מִן", "הַכָּבוּשׁ", "אֵינוֹ", "אָסוּר", "אֶלָּא", "מִן", "הַכֶּבֶשׁ", "שֶׁלַּיָּרָק.", "כָּבוּשׁ", "שֶׁאֵינִי", "טוֹעֵם", "אָסוּר", "בְּכָל", "הַכְּבוּשִׁים.", "מִן", "הַשֶּׁלֶק", "אֵינוֹ", "אָסוּר", "אֶלָּא", "מִן", "הַשֶּׁלֶק", "שֶׁלַּבָּשָׂר", "דִּבְרֵי", "רִבִּי", "יְהוּדָה.", "שָׁלוּק", "שֶׁאֵינִי", "טוֹעֵם", "אָסוּר", "בְּכָל", "הַשְּׁלָקִים.", "מִן", "הַצָּלִי", "אֵינוֹ", "אָסוּר", "אֶלָּא", "מִן", "הַצָּלִי", "שֶׁלַּבָּשָׂר", "דִּבְרֵי", "רִבִּי", "יְהוּדָה.", "צָלִי", "שֶׁאֵינִי", "טוֹעֵם", "אָסוּר", "בְּכָל", "הַצְּלוּים."]
def words : List String := paragraph2 ++ paragraph3

def narrow (prepared typical : Bool) := prepared && typical
def broad (prepared : Bool) := prepared
def pan (pot other : Bool) := pot || other

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context6s2p1.drop 41).take 3 = ["דִּבְרֵי", "רִבִּי", "יְהוּדָה."]) else
  false

theorem foodAndCategory (p t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context6s2p1.drop 33).take 8 = ["מִן", "הַשֶּׁלֶק", "אֵינוֹ", "אָסוּר", "אֶלָּא", "מִן", "הַשֶּׁלֶק", "שֶׁלַּבָּשָׂר"] ∧
     (context6s2p1.drop 44).take 6 = ["שָׁלוּק", "שֶׁאֵינִי", "טוֹעֵם", "אָסוּר", "בְּכָל", "הַשְּׁלָקִים."] ∧
     (words.drop 5).take 12 = ["אֵיזוֹ", "הִיא", "מַעֲשֵׂה", "רוֹתְחָנָהּ.", "כְּגוֹן", "חִילְקָא", "טְרַגִיס", "וְטִיסָנֵי", "סוֹלֶת", "וְאוֹרֶז", "זְרִיד", "וְעֶרְסָן."]) ∧
    (narrow true true = broad true ∧ (narrow p t ≠ broad p ↔ p = true ∧ t = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem twoStrictInclusions (p q : Bool) :
    ((words.drop 29).take 11 = ["שֶׁכָּל", "הַיּוֹרֵד", "לַקְּדֵירָה", "יוֹרֵד", "לַלֹּפַּס", "וְיֵשׁ", "שֶׁיּוֹרֵד", "לַלֹּפַּס", "וְאֵינוֹ", "יוֹרֵד", "לַקְּדֵירָה."] ∧
     (words.drop 43).take 4 = ["כְּגוֹן", "החל", "מן", "נוּנְיָה."] ∧
     (words.drop 47).take 9 = ["הַנּוֹדֵר", "מִן", "הָאָפוּי", "בַתַּנּוּר", "אֵינוֹ", "אָסוּר", "אֶלָּא", "בְפַת", "בִּלְבָד."] ∧
     (words.drop 56).take 7 = ["מִן", "הַנַּעֲשִׂין", "בַּתַּנּוּר", "אָסוּר", "בְּכָל", "הַנַּעֲשִׂין", "בַּתַּנּוּר."]) ∧
    ((p = true → pan p q = true) ∧ pan false true = true ∧ narrow true false ≠ broad true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> decide

end Talmud.PotPanAndOvenExpressions
