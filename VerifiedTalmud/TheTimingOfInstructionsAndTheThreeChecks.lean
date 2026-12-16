import VerifiedTalmud.Catalog
/-! 7:1:1. Model the two sequences as separate cases in the mishna. With no effective revocation the instruction stands precisely if the initial request was effective. This does not decide the time of delivery. For the separate nodding case each flag records agreement with the expected answer, whether yes or no. A failed check anywhere defeats the stated test. -/
namespace Talmud.TheTimingOfInstructionsAndTheThreeChecks
open Catalog

def words : List String := ["משנה:", "מִי", "שֶׁאֲחָזוֹ", "קוֹרְדְּיַיקּוֹס", "וְאָמַר", "כִּתְבוּ", "גֵט", "לְאִשְׁתִּי", "לֹא", "אָמַר", "כְּלוּם.", "אָמַר", "כִּתְבוּ", "גֵט", "לְאִשְׁתִּי", "וַאֲחָזוֹ", "קוֹרְדְּיַיקּוֹס", "וְחָזַר", "וְאָמַר", "אַל", "תִּכְתְּבוּ", "אֵין", "דְּבָרָיו", "הָאַחֲרוֹנִים", "כְּלוּם.", "נִשְׁתַּתַּק", "אָמְרוּ", "לוֹ", "נִכְתּוֹב", "גֵּט", "לְאִשְׁתָּךְ", "וְהִרְכִּין", "בְּרֹאשׁוֹ", "בּוֹדְקִין", "אוֹתוֹ", "שְׁלֹשָׁה", "פְעָמִים.", "אִם", "אָמַר", "עַל", "לָאו", "לָאו", "וְעַל", "הֵן", "הֵן", "הֲרֵי", "אֵילּוּ", "יִכְתְּבוּ", "וְיִתְּנוּ."]

abbrev instruction1058 (validFirst validRevocation : Bool) := validFirst && !validRevocation
abbrev checks1058 (a b c : Bool) := a && b && c

theorem textualCase (v : Bool) :
    ((words.drop 1).take 10 = ["מִי", "שֶׁאֲחָזוֹ", "קוֹרְדְּיַיקּוֹס", "וְאָמַר", "כִּתְבוּ", "גֵט", "לְאִשְׁתִּי", "לֹא", "אָמַר", "כְּלוּם."] ∧
     (words.drop 21).take 4 = ["אֵין", "דְּבָרָיו", "הָאַחֲרוֹנִים", "כְּלוּם."]) ∧
    (instruction1058 v false = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a b c : Bool) :
    ((words.drop 33).take 4 = ["בּוֹדְקִין", "אוֹתוֹ", "שְׁלֹשָׁה", "פְעָמִים."] ∧
     (words.drop 37).take 12 = ["אִם", "אָמַר", "עַל", "לָאו", "לָאו", "וְעַל", "הֵן", "הֵן", "הֲרֵי", "אֵילּוּ", "יִכְתְּבוּ", "וְיִתְּנוּ."]) ∧
    (checks1058 a b c = false ↔ a = false ∨ b = false ∨ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.TheTimingOfInstructionsAndTheThreeChecks
