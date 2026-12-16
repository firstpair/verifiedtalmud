import VerifiedTalmud.Catalog
/-! 4:1:1. The scroll predicate lists the two expressly approved numbers. It gives no verdict about larger groups. The Torah rule here also covers Sabbath afternoon. Read the prohibition on decreasing and increasing as simultaneous lower and upper bounds. -/
namespace Talmud.TwoScrollReadersAndThreeTorahReaders
open Catalog

def words : List String := ["משנה:", "הַקּוֹרֵא", "אֶת", "הַמְּגִילָּה", "עוֹמֵד", "וְיוֹשֵׁב.", "קְרָאָהּ", "אֶחָד", "קְרָאוּהָ", "שְׁנַיִם", "יָצָא.", "מָקוֹם", "שֶׁנָּהֲגוּ", "לְבָרֵךְ", "יְבָרֵךְ.", "שֶׁלֹּא", "לְבָרֵךְ", "לֹא", "יְבָרֵךְ.", "בַּשֵּׁנִי", "וּבַחֲמִישִׁי", "וּבַשַׁבָּת", "בַּמִּנְחָה", "קוֹרִין", "שְׁלֹשָׁה.", "אֵין", "פּוֹחֲתִין", "מֵהֶן", "וְאֵין", "מוֹסִיפִין", "עֲלֵיהֶן.", "וְאֵין", "מַפְטִירִין", "בַּנָּבִיא.", "הַפּוֹתֵחַ", "וְהַחוֹתֵם", "בַּתּוֹרָה", "מְבָרֵךְ", "לְפָנֶיהָ", "וּלְאַחֲרֶיהָ:"]

abbrev scroll1123 (n : Nat) := n = 1 ∨ n = 2
abbrev torah1123 (n : Nat) := 3 ≤ n ∧ n ≤ 3

theorem textualCase (n : Nat) :
    ((words.drop 6).take 5 = ["קְרָאָהּ", "אֶחָד", "קְרָאוּהָ", "שְׁנַיִם", "יָצָא."] ∧
     (words.drop 19).take 12 = ["בַּשֵּׁנִי", "וּבַחֲמִישִׁי", "וּבַשַׁבָּת", "בַּמִּנְחָה", "קוֹרִין", "שְׁלֹשָׁה.", "אֵין", "פּוֹחֲתִין", "מֵהֶן", "וְאֵין", "מוֹסִיפִין", "עֲלֵיהֶן."]) ∧
    (scroll1123 n → ¬ torah1123 n) := by
  refine ⟨by decide, ?_⟩
  unfold scroll1123 torah1123
  omega

theorem consequence (n : Nat) :
    ((words.drop 19).take 12 = ["בַּשֵּׁנִי", "וּבַחֲמִישִׁי", "וּבַשַׁבָּת", "בַּמִּנְחָה", "קוֹרִין", "שְׁלֹשָׁה.", "אֵין", "פּוֹחֲתִין", "מֵהֶן", "וְאֵין", "מוֹסִיפִין", "עֲלֵיהֶן."]) ∧
    (torah1123 n ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold torah1123
  omega

end Talmud.TwoScrollReadersAndThreeTorahReaders
