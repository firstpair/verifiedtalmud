import VerifiedTalmud.Catalog
/-! 7:5:5. The teaching reported by Rabbi Abbahu distinguishes making the oil from applying it. Counting the two prohibitions separately matters precisely when both are violated. The combined clause and the separate count agree on whether any violation occurred. The combined clause alone cannot determine whether both occurred. -/
namespace Talmud.SharedPenaltySeparateProhibitions
open Catalog

def words : List String := ["וְהָא", "רִבִּי", "יוֹחָנָן", "מַקְשֵׁי", "לָהּ", "מְנָן", "תֵּיתִי", "לֵיהּ.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "שְׁנֵי", "לָאוִין", "וְכָרֵת", "אֶחָד", "לָאוִין", "חוֹלְקִין", "אֶת", "הַהִכָּרֵת.", "מַה", "טַעַם.", "עַל", "בְּשַֹר", "אָדָם", "לֹא", "יִיסָךְ", "וּבְמַתְכֻּנְתּוֹ", "לֹא", "תַעֲשׂוּ", "כָּמוֹהוּ.", "וְכָתוּב", "אִישׁ", "אֲשֶׁר", "יִרְקַח", "כָּמוֹהוּ", "וַאֲשֶׁר", "יִתֵּן", "מִמֶּנּוּ", "עַל", "זָר", "וְנִכְרַת", "מֵעַמָּיו.", "הֲרֵי", "כָאן", "שְׁנֵי", "לָאוִין", "וְכָרֵת", "אֶחָד.", "לָאוִין", "חוֹלְקִין", "אֶת", "הַהִכָּרֵת.", "וְעוֹד", "מִן", "הָדָא.", "שְׁמוּאֵל", "בַּר", "אַבָּא", "בְעָא", "קוֹמֵי", "רִבִּי", "זְעוּרָה.", "וְיֵצְאוּ", "שְׁלָמִים", "וִיחַלְּקוּ", "עַל", "כָּל", "הַקֳּדָשִׁים", "בְּטוּמְאָה.", "אָמַר", "לֵיהּ.", "לְצוֹרֶךְ", "יָצְאוּ.", "לְמָעֵט", "קָדְשֵׁי", "בֶדֶק", "הַבַּיִת", "[לִמְעִילָה]", "שֶׁאֵין", "חַיָיבִין", "עֲלֵיהֶן", "מִשּׁוּם", "פִּיגּוּל", "וְנוֹתָר", "וְטָמֵא.", "וְלָא", "מַתְנִיתָא", "הִיא.", "קָדְשֵׁי", "הַמִּזְבֵּחַ", "מִצְטָרְפִין", "זֶה", "עִם", "זֶה", "לִמְעִילָה", "וְחַיָיבִין", "עֲלֵיהֶן", "מִשּׁוּם", "פִּיגּוּל", "וְנוֹתָר", "וְטָמֵא.", "מַה", "שֶׁאין", "כֵּן", "בְּקָדְשֵׁי", "בֶדֶק", "הַבַּיִת", "מִכֵּיוָן", "שֶׁאֵינָן", "מִצְטָרְפִין", "(אֵינָן)", "חוֹלְקִין.", "אָמַר", "רִבִּי", "חֲנִינָה.", "וְכֵן", "הִיא", "צְרִיכָה", "לֵיהּ.", "וִיחַלְּקוּ", "וְלֹא", "יִצְטָרְפוּ."]

def count (x y : Bool) := x.toNat + y.toNat
def combined (x y : Bool) := (x || y).toNat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 8).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 14).take 2 = ["רִבִּי", "הוֹשַׁעְיָה."]) else
  false

theorem textualCase (x y : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 16).take 8 = ["שְׁנֵי", "לָאוִין", "וְכָרֵת", "אֶחָד", "לָאוִין", "חוֹלְקִין", "אֶת", "הַהִכָּרֵת."] ∧
     (words.drop 26).take 9 = ["עַל", "בְּשַֹר", "אָדָם", "לֹא", "יִיסָךְ", "וּבְמַתְכֻּנְתּוֹ", "לֹא", "תַעֲשׂוּ", "כָּמוֹהוּ."]) ∧
    (count x y ≠ combined x y ↔ x = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence (x y : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 36).take 11 = ["אִישׁ", "אֲשֶׁר", "יִרְקַח", "כָּמוֹהוּ", "וַאֲשֶׁר", "יִתֵּן", "מִמֶּנּוּ", "עַל", "זָר", "וְנִכְרַת", "מֵעַמָּיו."] ∧
     (words.drop 47).take 6 = ["הֲרֵי", "כָאן", "שְׁנֵי", "לָאוִין", "וְכָרֵת", "אֶחָד."]) ∧
    ((combined x y = 0 ↔ count x y = 0) ∧ combined true true = combined true false ∧ count true true ≠ count true false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.SharedPenaltySeparateProhibitions
