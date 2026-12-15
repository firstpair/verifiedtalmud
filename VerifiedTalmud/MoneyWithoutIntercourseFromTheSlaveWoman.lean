import VerifiedTalmud.Catalog
/-! 1:1:3–5. The first flag says money was given, the second that intercourse took place. The derivations of Rebbi Abbahu in Rebbi Joḥanan’s name and from “she shall go free without money” show each suffices alone. The first flag says she leaves the marriage by a document, the second that the verse brackets her entering with her leaving. Both together make the document effective. -/
namespace Talmud.MoneyWithoutIntercourseFromTheSlaveWoman
open Catalog

def paragraph3 : List String := ["בְּכֶסֶף", "מְנַיִין.", "כִּי", "יִקַּח.", "מַגִּיד", "שֶׁנִּקְנֵית", "בְּכֶסֶף.", "בְּבִיאָה", "מְנַיִין.", "וּבְעָלָהּ.", "מַגִּיד", "שֶׁנִּקְנֵית", "בְּבִיאָה.", "הָיִיתִי", "אוֹמֵר.", "עַל", "יְדֵי", "זוֹ", "וְעַל", "יְדֵי", "זוֹ.", "כֶּסֶף", "בְּלֹא", "בִיאָה", "בִּיאָה", "בְלֹא", "כֶסֶף", "מְנַיִין.", "רִבִּי", "אַבָּהוּ", "בְשֶׁם", "רִבִּי", "יוֹחָנָן.", "כְּתִיב.", "כִּי", "יִמָּצֵא", "אִישׁ", "שׁוֹכֵב", "עִם", "אִשָּׁה", "בְעוּלַת", "בַּעַל.", "הַגַּע", "עַצְמָךְ.", "אֲפִילוּ", "לֹא", "קְנָיָיהּ", "אֶלָּא", "בְבִיאָה", "אָמְרָה", "תוֹרָה.", "הַבָּא", "אַחֲרָיו", "בְּחֶנֶק.", "לֹא", "סוֹף", "דָּבָר", "בִּכְדַרְכָּהּ", "אֶלָּא", "אֲפִילוּ", "שֶׁלֹּא", "כְדַרְכָּהּ.", "רִבִּי", "אַבָּהוּ", "בְשֶׁם", "רִבִּי", "יוֹחָנָן.", "לֹא", "צְרִיכָא", "שֶׁלֹּא", "מִכְּדַרְכָּהּ.", "אִין", "תֵּימַר", "מִכְּדַרְכָּהּ.", "לָמָּה", "לִי", "בְעָלָהּ.", "אֲפִילוּ", "אַחֵר.", "כַּיי", "דְתַנִּינָן", "תַּמָּן.", "בָּאוּ", "עָלֶיהָ", "שְׁנַיִם.", "הָרִאשׁוֹן", "בִּסְקִילָה", "וְהַשֵּׁינִי", "בְּחֶנֶק."]
def paragraph4 : List String := ["הָא", "לָמַדְנוּ", "בִּיאָה", "בְלֹא", "כֶסֶף.", "כֶֶּסֶף", "בְּלֹא", "בִיאָה", "מְנַיִין.", "וְיָצְאָה", "חִנָּם", "אֵין", "כָּסֶף.", "אִם", "אֲחֶרֶת", "יִקַּח", "לוֹ.", "מַה", "זוֹ", "בְּכֶסֶף", "אַף", "זוֹ", "בְּכֶסֶף."]
def paragraph5 : List String := ["בִּשְׁטָר.", "וְכָתַב", "לוֹ", "סֵפֶר", "כְּרִיתוּת", "וְנָתַן", "בְּיָדָהּ", "וְשִׁילְּחָהּ", "מִבֵּיתוֹ", "וְיָצְאָה", "מִבֵּיתוֹ", "וְהָלְכָה", "וְהָיְתָה", "לְאִישׁ", "אַחֵר.", "מַקִּישׁ", "הֲוַיָיתָהּ", "לִיצִיאָתָהּ.", "מַה", "יְצִיאָתָהּ", "בִּשְׁטָר", "אַף", "הֲוִיָיתָהּ", "בִּשְׁטָר."]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev acquired (money intercourse : Bool) : Bool := money || intercourse
abbrev documentWorks (leavesByDocument comparison : Bool) : Bool := leavesByDocument && comparison

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 28).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 7 = ["כֶּסֶף", "בְּלֹא", "בִיאָה", "בִּיאָה", "בְלֹא", "כֶסֶף", "מְנַיִין."]) ∧
    (acquired true false = true ∧ acquired false true = true ∧ acquired false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 127).take 9 = ["מַקִּישׁ", "הֲוַיָיתָהּ", "לִיצִיאָתָהּ.", "מַה", "יְצִיאָתָהּ", "בִּשְׁטָר", "אַף", "הֲוִיָיתָהּ", "בִּשְׁטָר."]) ∧
    (documentWorks a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MoneyWithoutIntercourseFromTheSlaveWoman
