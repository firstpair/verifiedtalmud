import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:5:7. Number the days of mourning from one. Permission on the third day is for private work only. Bar Kappara extends the bar through the third day, in line with his view that mourning is at full strength for three days. -/
namespace Talmud.MournerThirdDayWork
open Catalog

def words : List String := ["הֲרֵי", "שֶׁאֵין", "לוֹ", "מַה", "לוֹכַל.", "בַּיּוֹם", "הָרִאשׁוֹן", "וּבַשֵּׁינִי", "אֵינוֹ", "עוֹשֶׂה", "מְלָאכָה.", "בַּשְּׁלִישִׁי", "הוּא", "עוֹשֶׂה", "בְצִינְעָה.", "אֲבָל", "אָמְרוּ.", "תָּבוֹא", "מְאֵירָה", "לִשְׁכֵינָיו", "שֶׁהִצְרִיכוּהוּ", "לָכַךְ.", "בַּר", "קַפָּרָא", "אָמַר.", "אֲפִילוּ", "בַשְּׁלִישִׁי", "לֹא", "יַעֲשֶׂה", "כָל", "עִיקָּר.", "בַּר", "קַפָּרָא", "כְּדַעְתֵּיהּ.", "דְּבַר", "קַפָּרָא", "אָמַר.", "אֵין", "תּוֹקְפוֹ", "שֶׁלְאֵבֶל", "אֶלָּא", "עַד", "שֵׁלֹשָׁה", "יָמִים.", "רִבִּי", "אבָּא", "בְּרֵיהּ", "דְּרִבִּי", "פַּפַּי", "רִבִּי", "יְהוֹשֻׁעַ", "דְּסִיכְנִין", "בְּשֵׁם", "רִבִּי", "לֵוִי.", "כָּל", "תְּלָתָא", "יוֹמִין", "נַפְשָׁא", "טַיְיסָא", "עַל", "גּוּפָא.", "סְבִירָה", "דְהִיא", "חָזְרָה", "לְגַבֵּיהּ.", "כֵּיוָן", "דְּהִיא", "חַמְיָיא", "דְּאִישְׁתַּנֵּי", "זִיוֵיהוֹן", "דְּאַפּוֹי", "הִיא", "שָׁבְקָא", "לֵיהּ", "וְאָזְלָה", "לָהּ.", "לְאַחַר", "שְׁלשָׁה", "יָמִים", "הַכֶּרֶס", "נִבְקַעַת", "עַל", "פָּנָיו", "וְאוֹמֶרֶת", "לוֹ.", "הֵא", "[לָךְ]", "מַה", "שֶׁגָּזְלְתָּה", "וְחָמַסְתָּה", "וְנַתַתָּ", "בִי.", "רִבִּי", "חַגַּיי", "בְשֵׁם", "רִבִּי", "יֹאשִׁיָה", "מַיְיתֵי", "לָהּ", "מִן", "הָכָא.", "וְזֵירִיתִי", "פֶרֶשׁ", "עַל", "פְּנֵיכֶם", "וַאֲפִילוּ", "פֶּרֶשׁ", "חַגֵּיכֶם.", "בְּאוֹתַהּ", "הַשָּׁעָה", "אַךְ", "בְּשָׂרוֹ", "עָלָיו", "יִכְאָב", "וְנַפְשׁוֹ", "עָלָיו", "תֶּאֱבָל.", "אָרִיסָיו", "וַחֲכִירָיו", "וְקַבָּלָיו", "הֲרֵי", "אֵילּוּ", "עוֹשִׂין.", "אִיכָּרָיו", "וְסַפָּנָיו", "וּגְמַלָּיו", "אֵינָן", "עוֹשִׂין.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "הָיְתָה", "לוֹ", "פָרָה", "מְגַמֶּלֶת", "בָּעִיר", "הֲרֵי", "זֶה", "עוֹשֶׂה.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹסֵה.", "הָדָא", "דַתְּ", "אֲמַר", "בָּהוּא", "דְחַיָיב", "לֵיהּ.", "הָא", "בַתְּחִילָּה", "אָסוּר."]

def firstView (d : Nat) := 3 ≤ d
def kappara (d : Nat) := 4 ≤ d

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 22).take 3 = ["בַּר", "קַפָּרָא", "אָמַר."]) else
  if p = «rebbi-joshua-from-sikhnin» then decide ((words.drop 50).take 2 = ["יְהוֹשֻׁעַ", "דְּסִיכְנִין"]) else
  if p = «rabbi-levi» then decide ((words.drop 54).take 1 = ["לֵוִי."]) else
  false


def participant (p : Person) : Bool :=
  if p = «abba-son-of-pappi-berakhot» then decide ((words.drop 44).take 5 = ["רִבִּי", "אבָּא", "בְּרֵיהּ", "דְּרִבִּי", "פַּפַּי"]) else
  if p = «rabbi-haggai» then decide ((words.drop 93).take 2 = ["רִבִּי", "חַגַּיי"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 96).take 2 = ["רִבִּי", "יֹאשִׁיָה"]) else
  if p = «malachi» then decide ((words.drop 102).take 4 = ["וְזֵירִיתִי", "פֶרֶשׁ", "עַל", "פְּנֵיכֶם"]) else
  if p = «book-of-job» then decide ((words.drop 111).take 4 = ["אַךְ", "בְּשָׂרוֹ", "עָלָיו", "יִכְאָב"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 129).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 144).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  false

theorem textualCase (d : Nat) :
    (participant «abba-son-of-pappi-berakhot» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «rabbi-yoshiah» = true ∧
     participant «malachi» = true ∧
     participant «book-of-job» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((inPassage «bar-kappara» = true ∧
     inPassage «rebbi-joshua-from-sikhnin» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 5).take 10 = ["בַּיּוֹם", "הָרִאשׁוֹן", "וּבַשֵּׁינִי", "אֵינוֹ", "עוֹשֶׂה", "מְלָאכָה.", "בַּשְּׁלִישִׁי", "הוּא", "עוֹשֶׂה", "בְצִינְעָה."]) ∧
    (1 ≤ d → (firstView d ↔ d ≠ 1 ∧ d ≠ 2))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold firstView
  omega

theorem consequence (d : Nat) :
    (participant «abba-son-of-pappi-berakhot» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «rabbi-yoshiah» = true ∧
     participant «malachi» = true ∧
     participant «book-of-job» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((inPassage «bar-kappara» = true ∧
     inPassage «rebbi-joshua-from-sikhnin» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 25).take 6 = ["אֲפִילוּ", "בַשְּׁלִישִׁי", "לֹא", "יַעֲשֶׂה", "כָל", "עִיקָּר."]) ∧
    ((firstView d ∧ ¬ kappara d) ↔ d = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold firstView kappara
  omega

end Talmud.MournerThirdDayWork
