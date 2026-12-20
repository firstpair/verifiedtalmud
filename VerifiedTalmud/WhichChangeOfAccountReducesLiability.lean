import VerifiedTalmud.Catalog
/-! 8:4:1. Model the five causes as equal for the borrower and complete denial as a sixth answer. Exhaust the pairs. A real loss must be one of the five for denial to save anything. Limit the reports here to the five events. Classify theft and loss together. The general rule determines the direction of a change across classes. Keep the teaching next to Rabbi’s comment distinct. If every equal assessment sufficed for oath liability it would include this explicit exempt pair. This is a scope test without a proposed harmonization. -/
namespace Talmud.WhichChangeOfAccountReducesLiability
open Catalog

def words : List String := ["משנה:", "אָמַר", "לַשּׁוֹאֵל", "אֵיכָן", "שׁוֹרִי", "אָמַר", "לוֹ", "מֵת", "וְהוּא", "שֶׁנִּשְׁבַּר", "אוֹ", "נִשְׁבָּה", "אוֹ", "נִגְנַב", "אוֹ", "אָבַד.", "נִשְׁבַּר", "וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבָּה", "אוֹ", "נִגְנַב", "אוֹ", "אָבַד.", "נִשְׁבָּה", "וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבַּר", "אוֹ", "נִגְנַב", "אוֹ", "אָבַד.", "נִגְנַב", "וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבַּר", "אוֹ", "נִשְׁבָּה", "אוֹ", "אָבַד.", "אָבַד", "וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבַּר", "אוֹ", "נִשְׁבָּה", "אוֹ", "נִגְנַב.", "מַשְׁבִּיעֲךָ", "אֲנִי", "וְאָמַר", "אָמֵן", "פָּטוּר:", "אֵיכָן", "שׁוֹרִי", "אָמַר", "לוֹ", "אֵינִי", "יוֹדֵעַ", "מָה", "אַתָּה", "שָׂח", "וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבַּר", "אוֹ", "נִשְׁבָּה", "אוֹ", "נִגְנַב", "אוֹ", "אָבַד.", "מַשְׁבִּיעֲךָ", "אֲנִי", "וְאָמַר", "אָמֵן", "חַיָיב.", "אָמַר", "לְנוֹשֵׂא", "שָׂכָר", "וְהַשּׂוֹכֵר", "אֵיכָן", "שׁוֹרִי", "אָמַר", "לוֹ", "מֵת", "וְהוּא", "שֶׁנִּשְׁבַּר", "אוֹ", "נִשְׁבָּה.", "נִשְׁבַּר", "וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבָּה.", "נִשְׁבָּה", "וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבַּר.", "נִגְנַב", "וְהוּא", "שֶׁאָבַד.", "אָבַד", "וְהוּא", "שֶׁנִּגְנַב.", "מַשְׁבִּיעֲךָ", "אֲנִי", "וְאָמַר", "אָמֵן", "פָּטוּר.", "מֵת", "אוֹ", "נִשְׁבַּר", "אוֹ", "נִשְׁבָּה", "וְהוּא", "שֶׁנִּגְנַב", "אוֹ", "אָבַד.", "מַשְׁבִּיעֲךָ", "אֲנִי", "וְאָמַר", "אָמֵן", "חַיָיב.", "אָבַד", "אוֹ", "נִגְנַב", "וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבַר", "אוֹ", "נִשְׁבָּה", "פָּטוּר.", "זֶה", "הַכְּלָל", "כָּל", "הַנִּשְׁבָּע", "לְהָקֵל", "עַל", "עַצְטוֹ", "חַיָיב.", "לְהַחְמִיר", "עַל", "עַצְמוֹ", "פָּטוּר."]
def context8s4p2 : List String := ["הלכה:", "תַּנֵּי.", "לֹא", "לְהָקֵל", "וְלֹא", "לְהַחֲמִיר", "חַיָיב.", "אָמַר", "רִבִּי.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "אָמַר", "לַשּׁוֹאֵל", "אָמַר", "לְשׁוֹמֵר", "חִנָּם", "אָמַר", "לְנוֹשֵׂא", "שָׂכָר", "וְהַשּׂוֹכֵר.", "אֵיכָן", "שׁוֹרִי.", "אָמַר", "לוֹ.", "מֵת.", "מָהוּ", "שֶׁיֹּאמַר", "לוֹ.", "בּוֹא", "וְהִשָּׁבַע", "לִי", "שֶׁלֹּא", "נָתַתָּה", "עֵינֶיךָ", "בָהּ", "לְגוֹזְלָהּ.", "מִכָּל", "מָקוֹם", "אֵינוֹ", "מְשַׁלֵּם.", "מָהוּ", "דְיֵימַר", "לֵיהּ.", "אֲפִילוּ", "דְאַתְּ", "יְהַב", "לִי", "כַמָּה", "דִּידִי", "אֲנָא", "בָעֵי", "גַבָּךְ."]


inductive Report where
  | died | broken | captured | stolen | lost | denied
  deriving DecidableEq
def borrower (r : Report) := decide (r ≠ .denied)
def hired (r : Report) := decide (r = .stolen ∨ r = .lost)
def reduces (assess : Report → Bool) (truth sworn : Report) :=
  assess truth && !assess sworn

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context8s4p2.drop 7).take 2 = ["אָמַר", "רִבִּי."]) else
  false

theorem fiveAccounts (t s : Report) :
    ((words.drop 1).take 15 = ["אָמַר", "לַשּׁוֹאֵל", "אֵיכָן", "שׁוֹרִי", "אָמַר", "לוֹ", "מֵת", "וְהוּא", "שֶׁנִּשְׁבַּר", "אוֹ", "נִשְׁבָּה", "אוֹ", "נִגְנַב", "אוֹ", "אָבַד."] ∧
     (words.drop 43).take 14 = ["אָבַד", "וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבַּר", "אוֹ", "נִשְׁבָּה", "אוֹ", "נִגְנַב.", "מַשְׁבִּיעֲךָ", "אֲנִי", "וְאָמַר", "אָמֵן", "פָּטוּר:"] ∧
     (words.drop 61).take 5 = ["אֵינִי", "יוֹדֵעַ", "מָה", "אַתָּה", "שָׂח"] ∧
     (words.drop 76).take 5 = ["מַשְׁבִּיעֲךָ", "אֲנִי", "וְאָמַר", "אָמֵן", "חַיָיב."]) ∧
    (reduces borrower t s = true ↔ t ≠ .denied ∧ s = .denied) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem paidGuard (t s : Report) :
    ((words.drop 81).take 4 = ["אָמַר", "לְנוֹשֵׂא", "שָׂכָר", "וְהַשּׂוֹכֵר"] ∧
     (words.drop 104).take 6 = ["נִגְנַב", "וְהוּא", "שֶׁאָבַד.", "אָבַד", "וְהוּא", "שֶׁנִּגְנַב."] ∧
     (words.drop 115).take 9 = ["מֵת", "אוֹ", "נִשְׁבַּר", "אוֹ", "נִשְׁבָּה", "וְהוּא", "שֶׁנִּגְנַב", "אוֹ", "אָבַד."] ∧
     (words.drop 139).take 12 = ["זֶה", "הַכְּלָל", "כָּל", "הַנִּשְׁבָּע", "לְהָקֵל", "עַל", "עַצְטוֹ", "חַיָיב.", "לְהַחְמִיר", "עַל", "עַצְמוֹ", "פָּטוּר."]) ∧
    (t ≠ .denied → s ≠ .denied → (reduces hired t s = true ↔ (t = .stolen ∨ t = .lost) ∧ (s = .died ∨ s = .broken ∨ s = .captured))) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem neutralReports :
    (inPassage «rabi» = true ∧
     (context8s4p2.drop 2).take 5 = ["לֹא", "לְהָקֵל", "וְלֹא", "לְהַחֲמִיר", "חַיָיב."] ∧
     (words.drop 104).take 11 = ["נִגְנַב", "וְהוּא", "שֶׁאָבַד.", "אָבַד", "וְהוּא", "שֶׁנִּגְנַב.", "מַשְׁבִּיעֲךָ", "אֲנִי", "וְאָמַר", "אָמֵן", "פָּטוּר."]) ∧
    (hired .lost = hired .stolen ∧ reduces hired .stolen .lost = false ∧ reduces hired .lost .stolen = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichChangeOfAccountReducesLiability
