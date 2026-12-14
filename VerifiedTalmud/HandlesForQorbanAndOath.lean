import VerifiedTalmud.Catalog
/-! 1:2:4. “I am obligated” is a handle for a sacrifice (2 in the model); “I am” alone is a handle for nezirut (1). People put the word oath first; without it no oath is caught. Rebbi Yose is the Amora, identified in this project with Rabbi Yose bar Zevida (an assumption). Rebbi Mattaniah adds a parallel from everyday speech. -/
namespace Talmud.HandlesForQorbanAndOath
open Catalog

def words : List String := ["הֲרֵינִי.", "יָד", "לַנְּזִירוּת.", "הֲרֵי", "עָלַי.", "יָד", "לְקָרְבָּן.", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "תּוֹפְשִׂין", "אוֹתוֹ", "מִשּׁוּם", "יָד", "לְקָרְבָּן.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בָּעֵי.", "אָמַר.", "לֹא", "אוֹכַל", "לָךְ.", "תּוֹפְשִׂין", "אוֹתוֹ", "מִשּׁוּם", "יָד", "לִשְׁבוּעָה.", "אָמַר", "רִבִּי", "יוֹסֵי.", "אוֹרְחֵיהּ", "דְּבַר", "נַשָּׁא", "מֵימַר.", "שְׁבוּעָה", "לֹא", "אוֹכַל", "לָךְ.", "דִּלְמָא", "לֹאוֹכַל", "לָךְ", "שְׁבוּעָה.", "אָמַר", "רִבִּי", "מַתַּנְיָיה.", "אוֹרְחֵיהּ", "דְּבַר", "נַשָּׁא", "מֵימַר.", "קָנְתָה", "דְכוּלְבָּה.", "דִּילְמָא", "כּוּלְבָּה", "דְּקָנְתָא."]

abbrev handleFor (saysObligated saysIAm : Bool) : Nat := if saysObligated then 2 else if saysIAm then 1 else 0
abbrev oathHandle (oathFirst saysOath : Bool) := saysOath && oathFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 7).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rebbi-hoshaia-the-father-of-the-mishnah» then decide ((words.drop 10).take 2 = ["רִבִּי", "הוֹשַׁעְיָה."]) else
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 17).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 31).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."]) else
  if p = «rebbi-mattaniah» then decide ((words.drop 47).take 2 = ["רִבִּי", "מַתַּנְיָיה."]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-hoshaia-the-father-of-the-mishnah» = true ∧
     inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rebbi-mattaniah» = true ∧
     (words.drop 7).take 10 = ["רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "תּוֹפְשִׂין", "אוֹתוֹ", "מִשּׁוּם", "יָד", "לְקָרְבָּן."]) ∧
    (handleFor true i = 2 ∧ handleFor false true = 1) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-hoshaia-the-father-of-the-mishnah» = true ∧
     inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rebbi-mattaniah» = true ∧
     (words.drop 34).take 8 = ["אוֹרְחֵיהּ", "דְּבַר", "נַשָּׁא", "מֵימַר.", "שְׁבוּעָה", "לֹא", "אוֹכַל", "לָךְ."]) ∧
    (oathHandle o false = false ∧ oathHandle true true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.HandlesForQorbanAndOath
