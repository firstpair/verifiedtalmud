import VerifiedTalmud.Catalog
/-! 2:1:1. For the listed comparison formulas use the distinction between a prohibition by vow and an independently prescribed restriction. In this test the comparison to these priestly portions does not make a binding vow. For the three actions in the last clause the oath operates without comparing an object to something already restricted. This records the mishnah’s outcome only. -/
namespace Talmud.InherentAndDeclaredRestrictions
open Catalog

def words : List String := ["משנה:", "אֵילּוּ", "נְדָרִים", "מוּתָּרִין", "חוּלִין", "שֶׁאוֹכַל", "לָךְ", "כַּבְּשַׂר", "חֲזִיר", "כַּעֲבוֹדָה", "זָרָה", "כַּנְּבֵילוֹת", "כַּטְּרֵיפוֹת", "כַּשְּׁקָצִים", "כָּרְמָשִׂים", "כְּחַלַּת", "אַהֲרֹן", "וְכִתְרוּמָתוֹ", "מוּתָּר.", "הָאוֹמֵר", "לְאִשְׁתּוֹ", "הֲרֵי", "אַתְּ", "עָלַי", "כְּאִימָּא", "פּוֹתְחִין", "לוֹ", "פֶּתַח", "מִמָּקוֹם", "אַחֵר", "שֶׁלֹּא", "יָקֵל", "רֹאשׁוֹ", "לְכָךְ.", "קוֹנָם", "שֶׁאֵינִי", "יָשֵׁן", "שֶׁאֵינִי", "מְדַבֵּר", "שֶׁאֵינִי", "מְהַלֵּךְ", "הָאוֹמֵר", "לְאִשְׁתּוֹ", "קוֹנָם", "שֶׁאֵינִי", "מְשַׁמְּשֵׁךְ", "הֲרֵי", "זֶה", "בְּלֹא", "יַחֵל", "דְּבָרוֹ.", "שְׁבוּעָה", "שֶׁאֵינִי", "יָשֵׁן", "שֶׁאֵינִי", "מְדַבֵּר", "שֶׁאֵינִי", "מְהַלֵּךְ", "אָסוּר."]

def context2s1p1 : List String := ["משנה:", "אֵילּוּ", "נְדָרִים", "מוּתָּרִין", "חוּלִין", "שֶׁאוֹכַל", "לָךְ", "כַּבְּשַׂר", "חֲזִיר", "כַּעֲבוֹדָה", "זָרָה", "כַּנְּבֵילוֹת", "כַּטְּרֵיפוֹת", "כַּשְּׁקָצִים", "כָּרְמָשִׂים", "כְּחַלַּת", "אַהֲרֹן", "וְכִתְרוּמָתוֹ", "מוּתָּר.", "הָאוֹמֵר", "לְאִשְׁתּוֹ", "הֲרֵי", "אַתְּ", "עָלַי", "כְּאִימָּא", "פּוֹתְחִין", "לוֹ", "פֶּתַח", "מִמָּקוֹם", "אַחֵר", "שֶׁלֹּא", "יָקֵל", "רֹאשׁוֹ", "לְכָךְ.", "קוֹנָם", "שֶׁאֵינִי", "יָשֵׁן", "שֶׁאֵינִי", "מְדַבֵּר", "שֶׁאֵינִי", "מְהַלֵּךְ", "הָאוֹמֵר", "לְאִשְׁתּוֹ", "קוֹנָם", "שֶׁאֵינִי", "מְשַׁמְּשֵׁךְ", "הֲרֵי", "זֶה", "בְּלֹא", "יַחֵל", "דְּבָרוֹ.", "שְׁבוּעָה", "שֶׁאֵינִי", "יָשֵׁן", "שֶׁאֵינִי", "מְדַבֵּר", "שֶׁאֵינִי", "מְהַלֵּךְ", "אָסוּר."]
inductive Form where
  | ordinary | comparison | oath
  deriving DecidableEq
def binds (word : Form) (consecratedBySpeech : Bool) :=
  match word with
  | .ordinary => false
  | .comparison => consecratedBySpeech
  | .oath => true
def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((context2s1p1.drop 15).take 2 = ["כְּחַלַּת", "אַהֲרֹן"]) else
  false

theorem textualCase  :
    (inPassage «aaron» = true ∧
     (words.drop 15).take 4 = ["כְּחַלַּת", "אַהֲרֹן", "וְכִתְרוּמָתוֹ", "מוּתָּר."]) ∧
    (binds .comparison false = false ∧ binds .ordinary false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (bySpeech : Bool) :
    ((words.drop 51).take 8 = ["שְׁבוּעָה", "שֶׁאֵינִי", "יָשֵׁן", "שֶׁאֵינִי", "מְדַבֵּר", "שֶׁאֵינִי", "מְהַלֵּךְ", "אָסוּר."]) ∧
    (binds .oath bySpeech = true) := by
  refine ⟨by decide, ?_⟩
  cases bySpeech <;> decide

end Talmud.InherentAndDeclaredRestrictions
