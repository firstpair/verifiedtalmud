import VerifiedTalmud.Catalog
/-! 1:2:15. Model the suggested contrast before considering a condition reserving her earnings to the husband. Apply the reply to initial payment and hold the result for final payment fixed. -/
namespace Talmud.WhenDesignationMoneyIsGiven
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "הוֹשַׁעְיָה.", "כֵּיצַד", "הוּא", "מְיָיעֲדָהּ.", "אוֹמֵר", "לָהּ", "בִּפְנֵי", "שְׁנַיִם.", "הֲרֵי", "אַתְּ", "מְיוּעֶדֶת", "לִי.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה", "בְּסוֹף", "נוֹתֵן", "לָהּ", "כֶּסֶף", "לְיִיעוּדִים.", "עַל", "דַּעְתּוֹן", "דְּרַבָּנִין", "מִשָּׁעָה", "רִאשׁוֹנָה", "נִיתַּן", "כֶּסֶף", "לְיִיעוּדִים.", "מַה", "נַפְקָא", "מִבֵּינֵיהוֹן.", "מַעֲשֵׂה", "יָדֶיהָ.", "מָאן", "דְּאָמַר.", "בְּסוֹף", "נָתַן", "לָהּ", "כֶּסֶף", "לְיִיעוּדִים.", "מַעֲשֵׂה", "יָדֶיהָ", "שֶׁלְּבַעֲלָהּ.", "מָאן", "דְּאָמַר.", "מִשָּׁעָה", "רִאשׁוֹנָה", "נִיתַּן", "כֶּסֶף", "שֶׁלְּיִיעוּדִים.", "מַעֲשֵׂה", "יָדֶיהָ", "שֶׁלְּאָבִיהָ.", "אֲפִילוּ", "כְמָאן", "דְּאָמַר.", "מִשָּׁעָה", "רִאשׁוֹנָה", "נִיתַּן", "כֶּסֶף", "לְיִיעוּדִים.", "מַעֲשֵׂה", "יָדֶיהָ", "שֶׁלְּבַעֲלָהּ.", "נַעֲשֶׂה", "כְּאוֹמֵר", "לְאִשָּׁה.", "הֲרֵי", "אַתְּ", "מְקוּדֶּשֶׁת", "לִי", "עַל", "מְנָת", "שֶׁמַּעֲשֵׂה", "יָדַיִיךְ", "שֶׁלִּי."]

abbrev husbandEarns (paidAtEnd condition : Bool) := paidAtEnd || condition

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 16).take 4 = ["דְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 14).take 11 = ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה", "בְּסוֹף", "נוֹתֵן", "לָהּ", "כֶּסֶף", "לְיִיעוּדִים."] ∧
     (words.drop 25).take 8 = ["עַל", "דַּעְתּוֹן", "דְּרַבָּנִין", "מִשָּׁעָה", "רִאשׁוֹנָה", "נִיתַּן", "כֶּסֶף", "לְיִיעוּדִים."] ∧
     (words.drop 55).take 3 = ["מַעֲשֵׂה", "יָדֶיהָ", "שֶׁלְּאָבִיהָ."]) ∧
    (husbandEarns e false = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 69).take 12 = ["נַעֲשֶׂה", "כְּאוֹמֵר", "לְאִשָּׁה.", "הֲרֵי", "אַתְּ", "מְקוּדֶּשֶׁת", "לִי", "עַל", "מְנָת", "שֶׁמַּעֲשֵׂה", "יָדַיִיךְ", "שֶׁלִּי."]) ∧
    (husbandEarns false c = husbandEarns true false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhenDesignationMoneyIsGiven
