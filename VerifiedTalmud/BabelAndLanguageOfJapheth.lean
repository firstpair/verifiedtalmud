import VerifiedTalmud.Catalog
/-! 1:9:2. The position of a named speaker in an anonymous pair does not determine which count he holds. -/
namespace Talmud.BabelAndLanguageOfJapheth
open Catalog

def words : List String := ["הלכה:", "כָּתוּב", "וַיְהִי", "כָל", "הָאָרֶץ", "שָׂפָה", "אֶחָת", "וּדְבָרִים", "אֲחָדִים.", "רִבִּי", "לָעְזָר", "וְרִבִּי", "יוֹחָנָן.", "חַד", "אָמַר.", "שֶׁהָיוּ", "מְדַבְּרִים", "בְּשִׁבְעִים", "לָשׁוֹן.", "וְחוֹרָנָה", "אָמַר.", "שֶׁהָיוּ", "מְדַבְּרִין", "בִּלְשׁוֹן", "יְחִידוֹ", "שֶׁלְעוֹלָם", "בִּלְשׁוֹן", "הַקּוֹדֶשׁ.", "תַּנֵּי", "בַּר", "קַפָּרָא.", "יַפְתְּ", "אֱלֹהִים", "לְיֶפֶת", "וְיִשְׁכֹּן", "בְּאָהֳלֵי", "שֵׁם.", "שֶׁיְּהוּ", "מְדַבְּרִין", "בִּלְשׁוֹנוֹ", "שֵׁלְיֶפֶת", "בָּאוֹהֳלוֹ", "שֶׁלְשֵׁם.", "בְּנֵי", "יֶפֶת", "גּוֹמֶר", "וּמָגוֹג", "וְיָוָן", "וְתוּבָל", "וּמֶשֶׁךְ", "וְתִירָס.", "גוֹמֶר", "גֶּרְמַמְיָיה.", "מָגוֹג", "גּוֹתִיָיא.", "מָדַי", "כִּשְׁמוּעָהּ.", "יָוָון", "אֱוֶוסוּס.", "תּובָל", "וִותִנִיָיה.", "מֶשֶׁךְ", "מֶוסִיָיא.", "תִּירַס.", "רִבִּי", "סִימוֹן", "אָמַר.", "פָּרַס.", "וְרַבָּנִן", "אָמְרֵי.", "תְרַקָא.", "בְּנֵי", "גּוֹמֶר", "אַשְׁכְּנַז", "וְרִיפַת", "וְתוֹגַרְמָה.", "אַסִיָיא", "וְהַדִיַית", "וִגֶרְמַנִיקִיָּה.", "בְּנֵי", "יָוָן", "אֱלִישָׁה", "וְתַרְשִׁישׁ", "כִּתִּים", "וְדוֹדָנִים.", "אֶלִסטַרסִם", "אֶבֶּיָיה", "וְדַרְדָּנִיָיה.", "אֶת", "הָאַרְוָדִי", "רוֹדוֹס.", "אֶת", "הַצְּמָרִי", "חָמץ.", "אֶת", "הַחֲמָתִי", "חֲמַת.", "עַד", "לָשַׁע.", "רִבִּי", "לָעְזָר", "אָמַר.", "עַד", "קַלִּרָהֶ.", "רִבִּי", "יוּדָן", "בַּר", "שָׁלוֹם", "אָמַר.", "מִיכָּן", "לַתַּרְגוּם."]

def reports (x y : Nat) := (x = 1 ∧ y = 70) ∨ (x = 70 ∧ y = 1)
def permitted (speaksJapheth : Bool) (_otherLanguages : Nat) := speaksJapheth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 9).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["וְרִבִּי", "יוֹחָנָן."]) else
  if p = «bar-kappara» then decide ((words.drop 29).take 2 = ["בַּר", "קַפָּרָא."]) else
  if p = «yefet» then decide ((words.drop 33).take 1 = ["לְיֶפֶת"]) else
  false

theorem unordered (x y : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 4 = ["שֶׁהָיוּ", "מְדַבְּרִים", "בְּשִׁבְעִים", "לָשׁוֹן."] ∧
     (words.drop 21).take 7 = ["שֶׁהָיוּ", "מְדַבְּרִין", "בִּלְשׁוֹן", "יְחִידוֹ", "שֶׁלְעוֹלָם", "בִּלְשׁוֹן", "הַקּוֹדֶשׁ."]) ∧
    (reports x y ↔ x + y = 71 ∧ (x = 70 ∨ y = 70)) := by
  refine ⟨by decide, ?_⟩
  unfold reports
  omega

theorem nonexclusive (n : Nat) :
    (inPassage «bar-kappara» = true ∧
     inPassage «yefet» = true ∧
     (words.drop 31).take 6 = ["יַפְתְּ", "אֱלֹהִים", "לְיֶפֶת", "וְיִשְׁכֹּן", "בְּאָהֳלֵי", "שֵׁם."] ∧
     (words.drop 37).take 6 = ["שֶׁיְּהוּ", "מְדַבְּרִין", "בִּלְשׁוֹנוֹ", "שֵׁלְיֶפֶת", "בָּאוֹהֳלוֹ", "שֶׁלְשֵׁם."]) ∧
    (permitted true n = true ∧ permitted true (n+1) = true) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl⟩

end Talmud.BabelAndLanguageOfJapheth
