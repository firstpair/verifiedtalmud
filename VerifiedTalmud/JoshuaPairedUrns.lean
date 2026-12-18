import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 4:1:3. The allocation by lot attributed to Joshua pairs tribal names with allotments from two urns.
MODEL: Count draws without replacement. Track only pairing, leaving valuation payments and the Urim and Tummim separate.
-/
namespace Talmud.JoshuaPairedUrns
open Catalog

def test (v : Person) (a b k x y : Nat) := v=«joshua» ∧ (a=k+x ∧ b=k+y)

def attribution3 : List String := ["וְתַנֵּי", "כֵן.", "בִּשְׁתֵּי", "קַלְפִיּוֹת", "נִתְחַלְּקָה", "אֶרֶץ", "יִשְׂרָאֵל.", "אַחַת", "שֶׁהַגּוֹרָלוֹת", "נְתוּנִין", "בְּתוֹכָהּ", "וְאַחַת", "שֶׁשְּׁמוֹת", "הַשְּׁבָטִים", "בְּתוֹכָהּ.", "וּשְׁנֵי", "פִירְחֵי", "כְהוּנָה", "עוֹמְדִים.", "מַה", "שֶׁזֶּה", "מַעֲלֶה", "וָזֶה", "מַעֲלֶה", "זָכָה.", "בִּשְׁלֹשָׁה", "דְבָרִים", "נִתְחַלְּקָה", "אֶרֶץ", "יִשְׂרָאֵל.", "בְּגוֹרָלוֹת", "בְּאוּרִים", "וְתוּמִּים", "וּבִכְסָפִים.", "הָדָא", "הוּא", "דִּכְתִיב", "וַיַּשְׁלֵךְ", "לָהֶם", "יְהוֹשֻׁעַ", "גּוֹרָל", "לִפְנֵי", "יְי", "בַּמִּצְפֶּה.", "גּוֹרָל", "אֵילּוּ", "הַגּוֹרָלוֹת.", "לִפְנֵי", "יְי", "אֵילּוּ", "אוּרִים", "וְתוּמִּים.", "בֵּין", "רַב", "לִמְעָט.", "אֵילּוּ", "הַכְּסָפִים.", "אָמַר", "רִבִּי", "אַבִּין.", "אִילְמָלֵא", "שֶׁנָּתַן", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "חֵן", "כָּל", "מָקוֹם", "בְּעֵינֵי", "יוֹשְׁבָיו", "לֹא", "הָיְתָה", "אֶרֶץ", "יִשְׂרָאֵל", "מִתְחַלֶּקֶת", "לְעוֹלָם.", "וְתַנֵּי", "כֵן.", "שְׁלֹשָׁה", "חֵינִים", "הֵן.", "חֵן", "אִשָּׁה", "בְעֵינֵי", "בַעֲלְהּ.", "חֵן", "מָקוֹם", "בְּעֵינֵי", "יוֹשְׁבָיו.", "חֵן", "מִקַּח", "בְּעֵינֵי", "לוֹקְחָיו.", "רִבִּי", "אַבָּא", "בְרֵיהּ", "דְּרִבִּי", "פַּפַּי", "רִבִּי", "יְהוֹשֻׁעֻ", "דְּסִיכְנִין", "בְשֵׁם", "לֵוִי.", "אַף", "לְעָתִיד", "לָבוֹא", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "עוֹשֶׂה", "כֵן.", "הָדָא", "הִיא", "דִּכְתִיב", "וְנָתַתִּי", "לָכֶם", "לֵב", "חָדָשׁ", "וגו׳.", "וְנָתַתִּי", "לָכֶם", "לֵב", "בָּשָׂר", "וגו׳.", "שֶׁהוּא", "בוֹשֵׂר", "בְחֶלְקוֹ", "שֶׁלְחֲבֵירוֹ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-avin-unspecified» then decide ((attribution3.drop 58).take 2 = ["רִבִּי", "אַבִּין."]) else
  if p = «abba-son-of-pappi-berakhot» then decide ((attribution3.drop 93).take 5 = ["רִבִּי", "אַבָּא", "בְרֵיהּ", "דְּרִבִּי", "פַּפַּי"]) else
  if p = «rebbi-joshua-from-sikhnin» then decide ((attribution3.drop 98).take 3 = ["רִבִּי", "יְהוֹשֻׁעֻ", "דְּסִיכְנִין"]) else
  if p = «levi-b-sisi» then decide ((attribution3.drop 101).take 2 = ["בְשֵׁם", "לֵוִי."]) else
  false

theorem criterion (a b k x y : Nat) (h : test «joshua» a b k x y) :
    (participant «rabbi-avin-unspecified» = true ∧
     participant «abba-son-of-pappi-berakhot» = true ∧
     participant «rebbi-joshua-from-sikhnin» = true ∧
     participant «levi-b-sisi» = true) ∧
    ((x=y ↔ a=b) ∧ (x<y ↔ a<b)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a b k x y : Nat) (h : test «joshua» a b k x y) :
    (participant «rabbi-avin-unspecified» = true ∧
     participant «abba-son-of-pappi-berakhot» = true ∧
     participant «rebbi-joshua-from-sikhnin» = true ∧
     participant «levi-b-sisi» = true) ∧
    (x=0 ∨ y=0 ↔ k=min a b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.JoshuaPairedUrns
