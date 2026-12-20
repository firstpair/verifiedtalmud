import VerifiedTalmud.Catalog
/-! 4:3:1. Give true to a denial and false to acknowledgment. In sequence test the second denial after the first, and for simultaneous denials evaluate both before the loss of the other witness. Apply the accepted timely retraction in Yose’s explanation by changing the first answer. Contrast that case and the sequential one-pair case with two independent pairs, each initially able to establish the claim. -/
namespace Talmud.WhenTwoWitnessesDeny
open Catalog

def words : List String := ["משנה:", "כָּפְרוּ", "שְׁנֵיהֶם", "כְּאַחַת", "שְׁנֵיהֶן", "חַיָיבִין.", "בְּזֶה", "אַחַר", "זֶה", "הָרִאשׁוֹן", "חַיָיב", "וְהַשֵּׁנִי", "פָטוּר.", "כָּפַר", "אֶחָד", "וְהוֹדָה", "אֶחָד", "הַכּוֹפֵר", "חַיָיב.", "הָיוּ", "שְׁתֵּי", "כִתֵּי", "עֵדִים", "כָּפְרָה", "הָרִאשׁוֹנָה", "וְאַחַר", "כָּךְ", "כָּפְרָה", "הַשְּׁנִיָיה", "שְׁתֵּיהֶן", "חַיָיבוֹת", "מִפְּנֵי", "שֶׁהָעֵדוּת", "יְכוֹלָה", "לְהִתְקַיֵּם", "בִּשְׁתֵּיהֶן:"]
def context4s3p3 : List String := ["כֵּינִי", "מַתְנִיתָה.", "כָּפַר", "אֶחָד", "וְהוֹדָה", "אֶחָד", "הַכּוֹפֵר", "חַיָיב.", "אָמַר", "רִבִּי", "יוֹסֵי.", "מַתְנִיתָה", "וְהוּא", "שֶׁיַּחֲזוֹר", "בּוֹ", "שֵׁינִי", "בְתוֹךְ", "כְּדֵי", "דִיבּוּר", "הָרִאשׁוֹן.", "שֶׁאִם", "יַחֲזוֹר", "בּוֹ", "רִאשׁוֹן", "מְקַבְּלִין", "אוֹתוֹ.", "נַעֲשֶׂה", "שֵׁינִי", "רִאשׁוֹן."]


def charged (first second together : Bool) :=
  (first, second && (!first || together))
def countPairs (a b : Bool) := a.toNat + b.toNat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((context4s3p3.drop 8).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."]) else
  false

theorem lossOfEvidence (a b : Bool) :
    ((words.drop 1).take 5 = ["כָּפְרוּ", "שְׁנֵיהֶם", "כְּאַחַת", "שְׁנֵיהֶן", "חַיָיבִין."] ∧
     (words.drop 6).take 7 = ["בְּזֶה", "אַחַר", "זֶה", "הָרִאשׁוֹן", "חַיָיב", "וְהַשֵּׁנִי", "פָטוּר."] ∧
     (words.drop 13).take 6 = ["כָּפַר", "אֶחָד", "וְהוֹדָה", "אֶחָד", "הַכּוֹפֵר", "חַיָיב."]) ∧
    ((charged a b true ≠ charged a b false ↔ a = true ∧ b = true) ∧ charged false true false = (false,true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem recantation :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (context4s3p3.drop 20).take 9 = ["שֶׁאִם", "יַחֲזוֹר", "בּוֹ", "רִאשׁוֹן", "מְקַבְּלִין", "אוֹתוֹ.", "נַעֲשֶׂה", "שֵׁינִי", "רִאשׁוֹן."] ∧
     (words.drop 13).take 6 = ["כָּפַר", "אֶחָד", "וְהוֹדָה", "אֶחָד", "הַכּוֹפֵר", "חַיָיב."] ∧
     (words.drop 19).take 12 = ["הָיוּ", "שְׁתֵּי", "כִתֵּי", "עֵדִים", "כָּפְרָה", "הָרִאשׁוֹנָה", "וְאַחַר", "כָּךְ", "כָּפְרָה", "הַשְּׁנִיָיה", "שְׁתֵּיהֶן", "חַיָיבוֹת"]) ∧
    ((charged false true false).2 = true ∧ (charged true true false).2 = false ∧ countPairs true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhenTwoWitnessesDeny
