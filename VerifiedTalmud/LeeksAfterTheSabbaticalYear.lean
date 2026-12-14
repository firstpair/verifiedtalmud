import VerifiedTalmud.Catalog
/-! 6:4:2. The first flag marks Rebbi’s decree, the second leeks. He permitted buying vegetables at once, leeks excepted. The second flag marks their plea; after it he permitted leeks as well. -/
namespace Talmud.LeeksAfterTheSabbaticalYear
open Catalog

def words : List String := ["הלכה:", "בָּרִאשׁוֹנָה", "הָיָה", "הַיֶּרֶק", "אָסוּר", "בִּסְפָרֵי", "אֶרֶץ", "יִשְׂרָאֵל", "הִתְקִינוּ", "שֶׁיְּהֵא", "הַיֶּרֶק", "מוּתָּר", "בִּסְפָרֵי", "אֶרֶץ", "יִשְׂרָאֵל.", "אַף", "עַל", "פִּי", "כֵן", "הָיָה", "אָסוּר", "לְהָבִיא", "יֶרֶק", "מִחוּץ", "לָאָרֶץ", "לָאָרֶץ.", "הִתְקִינוּ", "שֶׁיְּהֵא", "מוּתָּר", "לְהָבִיא", "יֶרֶק", "מִחוּץ", "לָאָרֶץ", "לָאָרֶץ.", "אַף", "עַל", "פִּי", "כֵן", "הָיָה", "אָסוּר", "לִיקַח", "יֶרֶק", "בְּמוֹצָאֵי", "שְׁבִיעִית", "מִיַּד.", "רִבִּי", "הִתִּיר", "לִיקַח", "יֶרֶק", "בְּמוֹצָאֵי", "שְׁבִיעִית", "מִיַּד", "בַּר", "מִן", "קֶפַלּוֹטָא.", "מַה", "עָבְדוּן", "לֵיהּ", "צִיפֹּרָאיֵי", "אַלְבְּשׁוּנֵיהּ", "סַקָּא", "וְקִיטְמָא.", "וְאַיְיתוּנֵיהּ", "קוֹמֵי", "רִבִּי.", "אָמְרִין", "לֵיהּ", "מַה", "חָטָא", "דֵין", "מִן", "כָּל", "יַרְקָא", "וְשָׁרָא", "לִי", "לוֹן."]

abbrev mayBuyAtOnce (rebbiDecree isLeek : Bool) : Bool := rebbiDecree && !isLeek
abbrev mayBuyAfterPlea (isLeek pleaded : Bool) : Bool := !isLeek || pleaded

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 45).take 3 = ["רִבִּי", "הִתִּיר", "לִיקַח"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 45).take 9 = ["רִבִּי", "הִתִּיר", "לִיקַח", "יֶרֶק", "בְּמוֹצָאֵי", "שְׁבִיעִית", "מִיַּד", "בַּר", "מִן"]) ∧
    (mayBuyAtOnce true false = true ∧ mayBuyAtOnce true true = false ∧ mayBuyAtOnce false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 73).take 3 = ["וְשָׁרָא", "לִי", "לוֹן."]) ∧
    (mayBuyAfterPlea true true = true ∧ mayBuyAfterPlea true false = false ∧ mayBuyAfterPlea false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.LeeksAfterTheSabbaticalYear
