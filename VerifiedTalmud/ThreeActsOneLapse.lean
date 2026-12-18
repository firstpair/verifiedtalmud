import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 6:1:3. Zakkai counts separately for three kinds of worship in a single lapse. Yoḥanan answers with a single liability.
MODEL: Compare grouping by kind with grouping by lapse. To test the difference, partition the three reported distinct acts into one to three lapses.
-/
namespace Talmud.ThreeActsOneLapse
open Catalog

def test (v : Person) (byAct : Prop) (lapses count : Nat) := v=«rabbi-yochanan-b-napacha» ∧ 1≤lapses ∧ lapses≤3 ∧ (byAct ∧ count=3 ∨ ¬byAct ∧ count=lapses)

def attribution3 : List String := ["תַּנֵּי", "רַב", "זַכַּיי", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "זִיבֵּחַ", "וְקִיטֵּר", "נִיסַּךְ", "בְּהֶעֱלֵם", "אֶחָד", "חַיָיב", "עַל", "כָּל", "אַחַת", "וְאַחַת.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹחָנָן.", "בַּבְלַיָיא.", "עָבַרְתְּ", "בְּיָדָךְ", "תְּלָתָא", "נְהָרִין", "וְאִתַּבְּרָת.", "וְאֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "עַד", "דְּלָא", "יַתְבְּרִינָהּ", "בְּיָדֵהּ", "יֵשׁ", "כָּאן", "אַחַת", "וְאֵין", "כָּאן", "הֵנָּה.", "מָאן", "דְּתָבְרָהּ", "בְּיָדֵהּ", "יֵשׁ", "כָּאן", "הֵנָּה", "וְאֵין", "כָּאן", "אַחַת.", "רִבִּי", "בָּא", "בַּר", "מָמָל", "בְּעָא", "קוֹמֵי", "רִבִּי", "זְעִירָא.", "וִיהֵא", "חַיָיב", "עַל", "כָּל", "אַחַת.", "כְּמָה", "דְּתֵימַר", "בַּשַׁבָּת.", "לֹא", "תַעֲשֶׂה", "כָּל", "מְלָאכָה", "כְּלָל.", "לֹא", "תְבַעֲרוּ", "אֵשׁ", "בְּכָל", "מוֹשְׁבוֹתֵיכֶם", "פְּרָט.", "וַהֲלֹא", "הַבְעָרָה", "בִּכְלָל", "הָיָה", "וְיָצָא", "מִן", "הַכְּלָל", "לְלַמֵּד.", "מַה", "הַבְעָרָה", "מְיוּחֶדֶת", "מַעֲשֵׂה", "יְחִידִים", "וְחַיָיבִין", "עָלֶיהָ", "בִּפְנֵי", "עַצְמָהּ", "אַף", "כָּל", "מַעֲשֶׂה", "וּמַעֲשֶׂה", "שֶׁיֵּשׁ", "בּוֹ", "לְחַיֵיב", "עָלָיו", "בִּפְנֵי", "עַצְמוֹ.", "וָכָא.", "לֹא", "תָעָבְדֵּם.", "כְּלָל.", "לֹא", "תִשְׁתַּחֲוֶה", "פְּרָט.", "וַהֲלֹא", "הִשְׁתַּחֲוָּיָה", "בִּכְלָל", "הָיָה", "וְלָמָּה", "יָצָאת", "מִן", "הַכְּלָל.", "לְלַמֵּד.", "לוֹמַר", "לָךְ.", "מַה", "הִשְׁתַּחֲוָּיָה", "מְיוּחֶדֶת", "מַעֲשֵׂה", "יְחִידִים", "וְחַיָיבִין", "עָלֶיהָ", "בִּפְנֵי", "עַצְמָהּ", "אַף", "כָּל", "מַעֲשֶׂה", "וּמַעֲשֶׂה", "שֶׁיֵּשׁ", "בָּהּ", "לְחַיֵיב", "עָלָיו", "בִּפְנֵי", "עַצְמוֹ.", "אָמַר", "לָךְ.", "בַּשַּׁבָּת", "כָּלַל", "בְּמָקוֹם", "אֶחָד", "וּפִרֵט", "בְּמָקוּם", "אַחֵר.", "וּבַעֲבוֹדָה", "זָרָה", "כְּלָל", "שֶׁהוּא", "בְצַד", "הַפְּרָט.", "אָמַר", "לֵיהּ.", "וְהָכְתִיב", "לֹא", "תִשְׁתַּחֲוֶה", "לְאֵל", "אַחֵר.", "הֲרֵי", "שֶׁכָּלַל", "בְּמָקוֹם", "אֶחָד", "וּפִרֵט", "בְּמָקוֹם", "אַחֵר.", "אָמַר", "לֵיהּ.", "מִכֵּיוָן", "שֶׁאֵין", "אַתְּ", "לָמֵד", "מִצִּידּוֹ", "אֲפִילוּ", "מִמָּקוֹם", "אַחֵר", "אֵי", "אַתְּ", "לָמֵד.", "חֲבָרַיָיא", "אָמְרֵי.", "לֹא", "שַׁנְיָיא", "הִיא.", "בֵּין", "שֶׁכָּלַל", "בְּמָקוֹם", "אֶחָד", "וּפִרֵט", "בְּמָקוֹם", "אַחֵר", "בֵּין", "שֶׁכָּלַל", "וּפִרֵט", "בְּמָקוֹם", "אֶחָד", "כְּלָל", "וּפְרָט", "הוּא.", "בַּשַּׁבָּת", "כָּלַל", "וְאַחַר", "כָּךְ", "פִּרֵט.", "וּבַעֲבוֹדָה", "זָרָה", "פִּרֵט", "וְאַחַר", "כָּךְ", "כָּלַל.", "רִבִּי", "יוֹסֵי", "אוֹמֵר.", "לֹא", "שַׁנְיָיא.", "בֵּין", "שֶׁכָּלַל", "בְּמָקוֹם", "אֶחָד", "וּפִרֵט", "בְּמָקוֹם", "אַחֵר", "בֵּין", "שֶׁכָּלָל", "וּפִרֵט", "בְּמָקוֹם", "אֶחָד", "כְּלָל", "וּפְרָט", "הִיא.", "בַּשַּׁבָּת", "כָּלַל", "בַּעֲבוֹדָתָהּ", "וּפִרֵט", "בַּעֲבוֹדָתָה.", "וּבַעֲבוֹדָה", "זָרָה", "כָּלַל", "בַּעֲבוֹדָתָהּ", "וּפִרֵט", "לִמְלֶאכֶת", "הַגָּבוֹהַּ."]

def participant (p : Person) : Bool :=
  if p = «rav-zakkai-before-yohanan» then decide ((attribution3.drop 1).take 2 = ["רַב", "זַכַּיי"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((attribution3.drop 49).take 4 = ["רִבִּי", "בָּא", "בַּר", "מָמָל"]) else
  if p = «rav-zera» then decide ((attribution3.drop 55).take 2 = ["רִבִּי", "זְעִירָא."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution3.drop 213).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem criterion (l a b : Nat) (_h : test «rabbi-yochanan-b-napacha» True l a) (_k : test «rabbi-yochanan-b-napacha» False l b) :
    (participant «rav-zakkai-before-yohanan» = true ∧
     participant «rebbi-abba-b-rebbi-mamal» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (a=b+2 ↔ l=1) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (l a b : Nat) (_h : test «rabbi-yochanan-b-napacha» True l a) (_k : test «rabbi-yochanan-b-napacha» False l b) :
    (participant «rav-zakkai-before-yohanan» = true ∧
     participant «rebbi-abba-b-rebbi-mamal» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (a=b ↔ l=3) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ThreeActsOneLapse
