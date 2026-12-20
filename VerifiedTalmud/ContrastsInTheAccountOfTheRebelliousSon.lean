import VerifiedTalmud.Catalog
/-! 8:7:1, 8:7:2. Reverse both the group and the activity in the paired clauses. Avoid extending this table indiscriminately to sleep. Abbahu speaks of excess and Yonatan distinguishes the brief rest that restores concentration. Represent exhaustion of the family estate, violence and loss of learning as separate components of the narrative. The account supplies a forecast. The first component alone does not logically force the others. -/
namespace Talmud.ContrastsInTheAccountOfTheRebelliousSon
open Catalog

def paragraph1 : List String := ["משנה:", "בֵּן", "סוֹרֵר", "וּמוֹרֶה", "נִדּוֹן", "עַל", "שֵׁם", "סוֹפוֹ.", "אָמְרָה", "תוֹרָה", "יָמוּת", "זַכַּאי", "וְאַל", "יָמוּת", "חַיָיב.", "שֶׁמִּיתָתָן", "שֶׁל", "רְשָׁעִים", "הֲנָיָיה", "לָהֶן", "וַהֲנָיָיה", "לָעוֹלָם", "וְהַצַּדִּיקִים", "רַע", "לָהֶן", "וְרַע", "לָעוֹלָם.", "יַיִן", "וְשֵׁינָה", "לָרְשָׁעִים", "הֲנָיָיה", "לָהֶן", "וַהֲנָיָיה", "לָעוֹלָם", "וְלַצַּדִּיקִים", "רַע", "לָהֶן", "וְרַע", "לָעוֹלָם.", "פִּזּוּר", "לָרְשָׁעִים", "הֲנָיָיה", "לָהֶן", "וַהֲנָיָיה", "לָעוֹלָם", "וְלַצַּדִּיקִים", "רַע", "לָהֶן", "וְרַע", "לָעוֹלָם.", "כִּינּוּס", "לָרְשָׁעִים", "רַע", "לָהֶן", "וְרַע", "לָעוֹלָם", "וְלַצַּדִּיקִים", "הֲנָיָיה", "לָהֶן", "וַהֲנָיָיה", "לָעוֹלָם.", "שֶׁקֶט", "לָרְשָׁעִים", "רַע", "לָהֶן", "וְרַע", "לָעוֹלָם", "וְלַצַּדִּיקִים", "הֲנָיָיה", "לָהֶן", "וַהֲנָיָיה", "לָעוֹלָם:"]
def paragraph2 : List String := ["הלכה:", "בֵּן", "סוֹרֵר", "וּמוֹרֶה", "כול׳.", "צָפָה", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "שֶׁסּוֹף", "זֶה", "עָתִיד", "לְגַמֵּר", "נִיכְסֵי", "אָבִיו", "וְאֶת", "נִיכְסֵי", "אִמּוֹ", "וְיוֹשֵׁב", "לוֹ", "בְפָרָשַׁת", "דְּרָכִים", "וּמְקַפֵּחַ", "אֶת", "הַבִּרְיוֹת", "וְהוֹרֵג", "אֶת", "הַנְּפָשׁוּת", "וְסוֹפוֹ", "לְשַׁכֵּחַ", "אֶת", "תַּלְמוּדוֹ.", "וְאָמְרָה", "תוֹרָה", "מוּטָּב", "שֶׁיָּמוּת", "זַכַּאי", "וְאַל", "יָמוּת", "חַיָיב.", "שֶׁמִּיתָתָן", "שֶׁלָּרְשָׁעִים", "הֲנָיָיה", "לָהֶן", "וַהֲנָאָה", "לָעוֹלָם", "וְלַצַּדִּיקִים", "רַע", "לָהֶן", "וְרַע", "לָעוֹלָם."]
def context8s7p3 : List String := ["יַיִן", "וְשֵׁינָה", "לָרְשָׁעִים", "הֲנָיָיה", "לָהֶן", "וַהֲנָיָיה", "לָעוֹלָם", "וְלַצַּדִּיקִים", "רַע", "לָהֶן", "וְרַע", "לָעוֹלָם.", "אָמַר", "רִבִּי", "אַבָּהוּ.", "וּבִלְבַד", "יַיִן", "עִם", "רוֹב", "שֵׁינָה.", "אָמַר", "רִבִּי", "יוֹנָתָן.", "יְשֵׁינִים", "הֵן", "קִימְעָא", "מִפְּנֵי", "שֶׁתְּהֵא", "דַעְתָן", "מְיוּשֶּׁבֶת."]
def words : List String := paragraph1 ++ paragraph2

def approval (just gathering : Bool) := decide (just = gathering)
def generalization (excess restful : Bool) := excess && !restful
def future (squander waylay forget : Bool) := squander && waylay && forget

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context8s7p3.drop 12).take 3 = ["אָמַר", "רִבִּי", "אַבָּהוּ."]) else
  if p = «rabbi-yonatan» then decide ((context8s7p3.drop 20).take 3 = ["אָמַר", "רִבִּי", "יוֹנָתָן."]) else
  false

theorem inversePairs (j g : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (context8s7p3.drop 15).take 5 = ["וּבִלְבַד", "יַיִן", "עִם", "רוֹב", "שֵׁינָה."] ∧
     (context8s7p3.drop 23).take 7 = ["יְשֵׁינִים", "הֵן", "קִימְעָא", "מִפְּנֵי", "שֶׁתְּהֵא", "דַעְתָן", "מְיוּשֶּׁבֶת."] ∧
     (words.drop 39).take 11 = ["פִּזּוּר", "לָרְשָׁעִים", "הֲנָיָיה", "לָהֶן", "וַהֲנָיָיה", "לָעוֹלָם", "וְלַצַּדִּיקִים", "רַע", "לָהֶן", "וְרַע", "לָעוֹלָם."] ∧
     (words.drop 50).take 11 = ["כִּינּוּס", "לָרְשָׁעִים", "רַע", "לָהֶן", "וְרַע", "לָעוֹלָם", "וְלַצַּדִּיקִים", "הֲנָיָיה", "לָהֶן", "וַהֲנָיָיה", "לָעוֹלָם."]) ∧
    (approval j g = approval (!j) (!g) ∧ approval j g ≠ approval j (!g) ∧ generalization true false ≠ generalization false true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases g <;> decide

theorem projection (v f : Bool) :
    ((words.drop 81).take 9 = ["שֶׁסּוֹף", "זֶה", "עָתִיד", "לְגַמֵּר", "נִיכְסֵי", "אָבִיו", "וְאֶת", "נִיכְסֵי", "אִמּוֹ"] ∧
     (words.drop 94).take 10 = ["וּמְקַפֵּחַ", "אֶת", "הַבִּרְיוֹת", "וְהוֹרֵג", "אֶת", "הַנְּפָשׁוּת", "וְסוֹפוֹ", "לְשַׁכֵּחַ", "אֶת", "תַּלְמוּדוֹ."]) ∧
    (future true v f = true ↔ v = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases f <;> decide

end Talmud.ContrastsInTheAccountOfTheRebelliousSon
