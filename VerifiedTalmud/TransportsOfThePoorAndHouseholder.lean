import VerifiedTalmud.Catalog
/-! 1:1:1. The first flag marks that the person removed the object from one domain, the second that he set it down in the other. One who does both is liable; the other is free. If one removed and the other set it down, both are free. There are two kinds of transport that are four, inside and outside alike. -/
namespace Talmud.TransportsOfThePoorAndHouseholder
open Catalog

def words : List String := ["משנה:", "יְצִיאוֹת", "הַשַּׁבָּת", "שְׁתַּיִם", "שֶׁהֵן", "אַרְבַּע", "בִּפְנִים", "וּשְׁתַּיִם", "שֶׁהֵן", "אַרְבַּע", "בַּחוּץ.", "בְּאֵי", "זָה", "צַד.", "הֶעָנִי", "עוֹמֵד", "בַּחוּץ", "וּבַעַל", "הַבַּיִת", "בִּפְנִים.", "פָּשַׁט", "הֶעָנִי", "אֶת", "יָדוֹ", "לִפְנִים", "וְנָתַן", "לְתוֹךְ", "יָדוֹ", "שֶׁל", "בַּעַל", "הַבַּיִת", "אוֹ", "שֶׁנָּטַל", "מִתּוֹכָה", "וְהוֹצִיא", "הֶעָנִי", "חַיָיב", "וּבַעַל", "הַבַּיִת", "פָּטוּר.", "פָּשַׁט", "בַּעַל", "הַבַּיִת", "אֶת", "יָדוֹ", "לַחוּץ", "וְנָתַן", "לְתוֹךְ", "יָדוֹ", "שֶׁל", "עָנִי", "אוֹ", "שֶׁנָּטַל", "מִתּוֹכָהּ", "וְהִכְנִיס", "בַּעַל", "הַבַּיִת", "חַיָיב", "וְהֶעָנִי", "פָּטוּר.", "פָּשַׁט", "הֶעָנִי", "אֶת", "יָדוֹ", "לִפְנִים", "וְנָטַל", "בַּעַל", "הַבַּיִת", "מִתּוֹכָהּ", "אוֹ", "שֶׁנָּתַן", "לְתוֹכָהּ", "וְהוֹצִיא", "שְׁנֵיהֶן", "פְּטוּרִין.", "פָּשַׁט", "בַּעַל", "הַבַּיִת", "אֶת", "יָדוֹ", "לַחוּץ", "וְנָטַל", "הֶעָנִי", "מִתּוֹכָהּ", "אוֹ", "שֶׁנָּתַן", "לְתוֹכָהּ", "וְהִכְנִיס", "שְׁנֵיהֶן", "פְּטוּרִין:"]

abbrev liable (extracts deposits : Bool) := extracts && deposits
abbrev transports : Nat := 2 * 2

theorem textualCase (e d : Bool) :
    ((words.drop 34).take 5 = ["וְהוֹצִיא", "הֶעָנִי", "חַיָיב", "וּבַעַל", "הַבַּיִת"]) ∧
    (liable e d = true ↔ (e = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 70).take 4 = ["שֶׁנָּתַן", "לְתוֹכָהּ", "וְהוֹצִיא", "שְׁנֵיהֶן"]) ∧
    (liable true false = false ∧ liable false d = false ∧ transports = 4) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TransportsOfThePoorAndHouseholder
