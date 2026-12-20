import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3:5:4. Read each exception as reversing the stated default location. The original impurity outside and derivative impurity inside are the two cases of agreement. Bar Kappara’s distinction prompts the question of location. Hold the source and status of the impurity fixed, leaving the difference between Bar Kappara and Yoḥanan open. Model the proposed condition on entry as preventing the enclosure from taking hold, without deciding the later objection. -/
namespace Talmud.TheEnclosureAndTheSecondTithe
open Catalog

def words : List String := ["וְקַשְׁיָא", "דְּבַר", "קַפָּרָא", "עַל", "דְּבֵית", "שַׁמַּי", "דְּבֵית", "שַׁמַּי", "אוֹמְרִים", "הַכֹּל", "יִיפָּדֶה", "וְיֵאָכֵל", "בִּפְנִים", "חוּץ", "מִשֶּׁנִּיטְמָא", "בְּאַב", "הַטּוּמְאָה", "בַּחוּץ.", "מָה", "בֵּין", "אַב", "הַטּוּמְאָה", "לִוְולַד", "הַטּוּמְאָה", "בֵּין", "בַּחוּץ", "בֵּין", "בִּפְנִים.", "זֶה", "וְזֶה", "לֹא", "דְּבַר", "תּוֹרָה", "הוּא.", "שֶׁלֹּא", "אוֹמְרִים", "אֵינוֹ", "מַעֲשֵׂר", "שֵׁינִי", "נִכְנַס", "וְיוֹצֵא.", "מֵעַתָּה", "לֹא", "יִיפָּדֶה", "שֶׁלֹּא", "יְהוּ", "אוֹמְרִים", "אֵינוֹ", "מַעֲשֵׂר", "שֵׁינִי", "נִכְנַס", "לִירוּשָׁלֵם", "וְנִפְדָּה.", "בְּשָׁעָה", "שֶׁנִּיטְמְאוּ", "בִּפְנִים", "מְחִיצָה", "תוֹפָסָתוֹ.", "בְּשָׁעָה", "שֶׁנִּיטְמָא", "בַּחוּץ", "אֵין", "מְחִיצָה", "תוֹפָסָתוֹ.", "וַאֲפִילוּ", "עַל", "דִּבֵית", "הִלֵּל", "לֵית", "הוּא", "מַקְשִׁיָיא.", "דְּבֵית", "הִלֵּל", "אוֹמְרִים", "הַכֹּל", "יִיפָּדֶה", "וְיֵאָכֵל", "בַּחוּץ", "חוּץ", "מִשֶּׁנִּיטְמָא", "בִּוְולַד", "הַטּוּמְאָה", "בִּפְנִים.", "מַה", "בֵּין", "וְולַד", "הַטּוּמְאָה", "בֵּין", "בַּחוּץ", "בֵּין", "בִּפְנִים", "זֶה", "וְזֶה", "לֹא", "מִדִּבְרֵיהֶן", "הוּא.", "בְּשֶׁהִכְנִיסָן", "עַל", "מְנָת", "שֶׁלֹּא", "תִתְפָּשֶׂנּוּ", "מְחִיצָה."]
def context3s5p3 : List String := ["תַּנֵּי", "בַּר", "קַפָּרָא", "אָמַר", "אַב", "הַַטּוּמְאָה", "דְּבַר", "תּוֹרָה", "וְולַד", "הַטּוּמְאָה", "מִדִּבְרֵיהֶן.", "רִבִּי", "יוֹחָנָן", "אָמַר", "בֵּין", "זֶה", "בֵין", "זֶה", "דְּבַר", "תּוֹרָה.", "וְקַשְׁיָא", "דְּבֵית", "שַׁמַּי", "עַל", "דְּרִבִּי", "יוֹחָנָן", "דְּבֵית", "שַׁמַּי", "אוֹמְרִים", "הַכֹּל", "יִיפָּדֶה", "וְיֵאָכֵל", "בִּפְנִים", "חוּץ", "מִשֶּׁנִּטְמָא", "בְּאַב", "הַטּוּמְאָה", "בַּחוּץ.", "מִה", "בֵּין", "וְולַד", "טוּמְאָה", "בַּחוּץ", "וּבֵין", "אַב", "הַטּוּמְאָה", "בַּחוּץ", "זֶה", "וְזֶה", "דְּבַר", "תּוֹרָה", "הוּא.", "וַאֲפִילוּ", "עַל", "דִּבְרֵי", "בֵית", "הִלֵּל", "לֹא", "מַקְשִׁיָיא.", "דְּבֵית", "הִלֵּל", "אָמְרִין", "הַכֹּל", "יִיפָּדֶה", "וְיֵאָכֵל", "בַּחוּץ", "חוּץ", "שֶׁנִּיטְמָא", "בִּוְלַד", "הַטּוּמְאָה", "בִּפְנִים.", "מָה", "בֵּין", "וְולַד", "הַטּוּמְאָה", "בִּפְנִים", "מָה", "בֵין", "אַב", "הַטּוּמְאָה", "בִּפְנִים", "זֶה", "וְזֶה", "לֹא", "דְּבַר", "תּוֹרָה", "הוּא.", "לֹא", "הֲוֵי", "בָּהּ", "רַבָּנִין", "אֶלָּא", "עַל", "דְּבַר", "קַפָּרָא."]


def shammaiInside (original within : Bool) := !original || within
def hillelInside (original within : Bool) := !original && within
def enclosure (within condition : Bool) := within && !condition

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 1).take 2 = ["דְּבַר", "קַפָּרָא"]) else
  if p = «house-of-shammai» then decide ((words.drop 6).take 3 = ["דְּבֵית", "שַׁמַּי", "אוֹמְרִים"]) else
  if p = «house-of-hillel» then decide ((words.drop 71).take 3 = ["דְּבֵית", "הִלֵּל", "אוֹמְרִים"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context3s5p3.drop 11).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר"]) else
  false

theorem agreement (p i : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «house-of-shammai» = true ∧
     inPassage «house-of-hillel» = true ∧
     (words.drop 13).take 5 = ["חוּץ", "מִשֶּׁנִּיטְמָא", "בְּאַב", "הַטּוּמְאָה", "בַּחוּץ."] ∧
     (words.drop 78).take 5 = ["חוּץ", "מִשֶּׁנִּיטְמָא", "בִּוְולַד", "הַטּוּמְאָה", "בִּפְנִים."]) ∧
    (shammaiInside p i = hillelInside p i ↔ p ≠ i) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

theorem twoAxes (i c : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context3s5p3.drop 4).take 7 = ["אַב", "הַַטּוּמְאָה", "דְּבַר", "תּוֹרָה", "וְולַד", "הַטּוּמְאָה", "מִדִּבְרֵיהֶן."] ∧
     (words.drop 53).take 5 = ["בְּשָׁעָה", "שֶׁנִּיטְמְאוּ", "בִּפְנִים", "מְחִיצָה", "תוֹפָסָתוֹ."] ∧
     (words.drop 58).take 6 = ["בְּשָׁעָה", "שֶׁנִּיטְמָא", "בַּחוּץ", "אֵין", "מְחִיצָה", "תוֹפָסָתוֹ."] ∧
     (words.drop 96).take 6 = ["בְּשֶׁהִכְנִיסָן", "עַל", "מְנָת", "שֶׁלֹּא", "תִתְפָּשֶׂנּוּ", "מְחִיצָה."]) ∧
    (enclosure i c ≠ enclosure i false ↔ i = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

end Talmud.TheEnclosureAndTheSecondTithe
