import VerifiedTalmud.Catalog
/-! 4:1:3, 4:1:4. Simon reports Yehoshua ben Levi’s ordinary greeting and Abba bar bar Ḥana reports Yoḥanan’s teacher and student greeting. For either positive duration use elapsed times between replies. The difference in timing tests alone settles no question about release. Separate a limb expressly tied to one of the restrictions from an unqualified reference to a vital organ. The activities in the text furnish the contrasting case. The test is confined to these forms. -/
namespace Talmud.SuccessiveAssentAndTheSubjectOfAVow
open Catalog

def paragraph3 : List String := ["אֶחָד", "שֶׁאָמַר.", "הֲרֵינִי", "נָזִיר", "מֵאָה", "יוֹם.", "וְשָׁמַע", "חֲבֵירוֹ", "וְאָמַר.", "וַאֲנִי", "מֵאָה", "יוֹם.", "וְחָזַר", "וְאָמַר.", "וַאֲנִי.", "נַעֲשֶׂה", "עִיקָּר", "טְפֵילָה.", "אֶחָד", "שֶׁאָמַר.", "הֲרֵינִי", "נָזִיר.", "וְאָמַר.", "אֲנִי.", "בְּתוֹךְ", "דִּיבּוּרוֹ", "שֶׁלָּרִאשׁוֹן.", "וְשָׁמַע", "חֲבֵירוֹ", "וְאָמַר.", "וַאֲנִי.", "בְּתוֹךְ", "כְּדֵי", "דִּיבּוּרוֹ", "שֶׁלַּשֵּׁינִי.", "הוּתַּר", "הָרִאשׁוֹן", "הוּתַּר", "הַשֵּׁנִי.", "הוּתַּר", "הַשֵּׁינִי", "לֹא", "הוּתַּר", "הַשְּׁלִישִּׁי.", "אֶחָד", "שֶׁאָמַר.", "הֲרֵינִי", "נָזִיר", "שְׁתַּיִם.", "וְשָׁמְעוּ", "שְׁנַיִם", "וְאָמְרוּ.", "וְאָנוּ.", "נְזִירִין", "שְׁתַּיִם", "אוֹ", "כָּל", "אֶחָד", "וְאֶחָד", "שְׁתַּיִם.", "הוּא", "הוּתַּר", "הוּתְּרוּ", "הֵן.", "לֹא", "הוּתַּר", "הוּא.", "שְׁנַיִם", "שֶׁאָמְרוּ.", "הֲרֵי", "אָנוּ", "נְזִירִין.", "וְשָׁמַע", "אֶחָד", "וְאָמַר.", "וַאֲנִי.", "תַּחַת", "שְׁנֵיהֶן", "נָזַר", "אוֹ", "תַחַת", "כָּל", "אֶחָד", "וְאֶחָד", "נָזַר.", "הוּתְּרוּ", "הֵן", "היום", "הוּא.", "הוּתַּר", "הן", "לֹא", "הוּתְּרוּ", "הֵן."]
def paragraph4 : List String := ["פִּי", "מִן", "הַיַּיִן.", "רֹאשִי", "מִן", "הַתִּגְלַחַת.", "יָדִי", "מִן", "הַטּוּמְאָה.", "רַגְלִי", "מִן", "הַטּוּמְאָה.", "רֹאשִׁי", "נָזִיר.", "כְּבֵידִי", "נְזִירָה.", "נָזִיר.", "הִילּוּכִי", "נָזִיר", "דִּיבּוּרִי", "נָזִיר.", "לֹא", "אָמַר", "כְּלוּם.", "לָמָּה.", "שֶׁהִתְפִּיס", "אֶת", "הַנֶּדֶר", "בְּדָבָר", "שֶׁהַנְּשָׁמָה", "תְלוּיָה", "בוֹ.", "נֶדֶר", "נֶדֶר.", "מַה", "נֶדֶר", "שֶׁנֶּאֱמַר", "לְהַלָּן", "דָּבָר", "שֶׁהַנְּשָׁמָה", "תְלוּיָה", "בוֹ.", "אַף", "נֶדֶר", "שֶׁנֶּאֱמַר", "כָּאן", "דָּבָר", "שֶׁהַנְּשָׁמָה", "תְלוּיָה", "בוֹ."]
def context4s1p2 : List String := ["הלכה:", "מִי", "שֶׁאָמַר.", "הֲרֵינִי", "נָזִיר.", "וְשָׁמַע", "חֲבֵירוֹ", "וְאָמַר.", "וַאֲנִי", "כול׳.", "כֵּן", "הִיא", "מַתְנִיתָא.", "וַאֲנִי", "וַאֲנִי.", "מָאן", "תַּנָּא", "וָוִים.", "רִבִּי", "יוּדָה.", "בְּרַם", "כְּרִבִּי", "מֵאִיר.", "אֲנִי", "אֲנִי.", "מַתְנִיתָא", "שֶׁהָיוּ", "כּוּלְּהֶם", "בְּתוֹךְ", "כְּדֵי", "דִיבּוּרוֹ", "שֶׁלָּרִאשׁוֹן.", "תַּנֵּי.", "הוּתַּר", "הָאֶמְצָעִי.", "מִמֶּנּוּ", "וּלְמַטָּן", "מוּתָּר.", "מִמֶּנּוּ", "וּלְמַעֲלָן", "אָסוּר.", "מַתְנִיתָא", "אֲפִילוּ", "אֵין", "כּוּלְּהֶם", "בְּתוֹךְ", "כְּדֵי", "דִיבּוּרוֹ", "שֶׁלָּרִאשׁוֹן", "אֶלָּא", "בְּתוֹךְ", "כְּדֵי", "דִּיבּוּרוֹ", "שֶׁלָּזֶה", "וְזֶה", "בְּתוֹךְ", "כְּדֵי", "דִּיבּוּרוֹ", "שֶׁלָּזֶה.", "כַּמָּה", "הוּא", "כְּדֵי", "דִיבּוּרוֹ.", "רִבִּי", "סִימוֹן", "בְּשֶׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "כְּדֵי", "שְׁאֵילַת", "שָׁלוֹם", "בֵּין", "אָדָם", "לַחֲבֵירוֹ.", "אַבָּא", "בַּר", "בַּר", "חָנָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כְּדֵי", "שְׁאֵילַת", "שֵׁלוֹם", "בֵּין", "הָרַב", "לַתַּלְמִיד", "וְיֹאמֶר", "לוֹ.", "שָׁלוֹם", "עָלֶיךָ", "רִבִּי."]
def words : List String := paragraph3 ++ paragraph4

def adjacent (limit first next : Nat) : Prop := first ≤ limit ∧ next ≤ limit
def original (limit first next : Nat) : Prop := first + next ≤ limit
def effective (specified vital activity : Bool) := !activity && (specified || vital)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((context4s1p2.drop 63).take 2 = ["רִבִּי", "סִימוֹן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((context4s1p2.drop 65).take 5 = ["בְּשֶׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «rabbah-bar-bar-chanah» then decide ((context4s1p2.drop 76).take 4 = ["אַבָּא", "בַּר", "בַּר", "חָנָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context4s1p2.drop 80).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem twoWindows (d a b : Nat) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context4s1p2.drop 70).take 6 = ["כְּדֵי", "שְׁאֵילַת", "שָׁלוֹם", "בֵּין", "אָדָם", "לַחֲבֵירוֹ."] ∧
     (context4s1p2.drop 83).take 6 = ["כְּדֵי", "שְׁאֵילַת", "שֵׁלוֹם", "בֵּין", "הָרַב", "לַתַּלְמִיד"] ∧
     (words.drop 24).take 3 = ["בְּתוֹךְ", "דִּיבּוּרוֹ", "שֶׁלָּרִאשׁוֹן."] ∧
     (words.drop 31).take 4 = ["בְּתוֹךְ", "כְּדֵי", "דִּיבּוּרוֹ", "שֶׁלַּשֵּׁינִי."] ∧
     (words.drop 39).take 5 = ["הוּתַּר", "הַשֵּׁינִי", "לֹא", "הוּתַּר", "הַשְּׁלִישִּׁי."]) ∧
    ((original d a b → adjacent d a b) ∧ (0 < d → adjacent d d d ∧ ¬ original d d d)) := by
  refine ⟨by decide, ?_⟩
  unfold original adjacent
  omega

theorem vitalMember (s : Bool) :
    ((words.drop 106).take 5 = ["רֹאשִׁי", "נָזִיר.", "כְּבֵידִי", "נְזִירָה.", "נָזִיר."] ∧
     (words.drop 111).take 7 = ["הִילּוּכִי", "נָזִיר", "דִּיבּוּרִי", "נָזִיר.", "לֹא", "אָמַר", "כְּלוּם."] ∧
     (words.drop 122).take 4 = ["בְּדָבָר", "שֶׁהַנְּשָׁמָה", "תְלוּיָה", "בוֹ."]) ∧
    (effective false true false ≠ effective false false true ∧ (effective s true false ≠ effective s false false ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SuccessiveAssentAndTheSubjectOfAVow
