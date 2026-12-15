import VerifiedTalmud.Catalog
/-! 5:12:1–4. Count discrete portions of a listed forbidden substance. Every positive quantity counts. Use the additional eating clause for the ox and the verbal analogy for the calf. Track what these arguments establish. -/
namespace Talmud.BenefitAndTheSmallestAdmixture
open Catalog

def paragraph1 : List String := ["משנה:", "אֵילּוּ", "אֲסוּרִין", "וְאוֹסְרִין", "כָּל", "שֶׁהֵן.", "יֵין", "נֶסֶךְ", "וַעֲבוֹדָה", "זָרָה", "וְעוֹרוֹת", "לְבוּבִין", "וְשׁוֹר", "הַנִּסְקָל", "וְעֶגְלָה", "עֲרוּפָה", "וְצִיפֳּרֵי", "מְצוֹרָע", "וְשֵׂיעָר", "נָזִיר", "וּפֶטֶר", "חֲמוֹר", "וּבָשָׂר", "בֶּחָלָב", "וְחוּלִּין", "שֶׁנִּשְׁחֲטוּ", "בָּעֲזָרָה.", "הֲרֵי", "אֵילּוּ", "אֲסוּרִין", "וְאוֹסְרִין", "בְּכָל", "שֶׁהֵן:"]
def paragraph2 : List String := ["הלכה:", "אֵילּוּ", "אֲסוּרִין", "וְאוֹסְרִין", "כָּל", "שֶׁהֵן", "כול׳.", "יֵין", "נֶסֶךְ", "וַעֲבוֹדָה", "זָרָה", "וְעוֹרוֹת", "לְבוּבִין", "על", "שֵׁם", "וְלֹא", "יִדְבַּק", "בְּיָדְךָ", "מְאוּמָה", "מִן", "הַחֵרֶם."]
def paragraph3 : List String := ["וְשׁוֹר", "הַנִּסְקָל.", "מִמַּשְׁמַע", "שֶׁנֶּאֱמַר", "יִסָּקֵל", "הַשּׁוֹר", "אֵינִי", "יוֹדֵעַ", "שֶׁלֹּא", "יֵאָכֵל.", "מַה", "תַלְמוּד", "לוֹמַר", "לֹא", "יֵאָכֵל.", "מִיכָּן", "שֶׁאָסוּר", "אַף", "בַּהֲנָיָיה."]
def paragraph4 : List String := ["עֶגְלָה", "עֲרוּפָה.", "שָׁם", "שָׁם.", "מַה", "שָׁם", "הָאָמוּר", "לְהַלָּן", "אָסוּר", "בַּהֲנָיָיה", "אַף", "שָׁם", "הָאָמוּר", "כָּאן", "אָסוּר", "בַּהֲנָיָיה."]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev affects (units : Nat) : Prop := 0 < units
abbrev benefitBar (ox extraReading analogy : Bool) := if ox then extraReading else analogy

theorem textualCase (a b : Nat) :
    ((words.drop 27).take 6 = ["הֲרֵי", "אֵילּוּ", "אֲסוּרִין", "וְאוֹסְרִין", "בְּכָל", "שֶׁהֵן:"]) ∧
    (affects (a + b) ↔ affects a ∨ affects b) := by
  refine ⟨by decide, ?_⟩
  unfold affects
  omega

theorem consequence (e a : Bool) :
    ((words.drop 64).take 9 = ["מַה", "תַלְמוּד", "לוֹמַר", "לֹא", "יֵאָכֵל.", "מִיכָּן", "שֶׁאָסוּר", "אַף", "בַּהֲנָיָיה."] ∧
     (words.drop 77).take 12 = ["מַה", "שָׁם", "הָאָמוּר", "לְהַלָּן", "אָסוּר", "בַּהֲנָיָיה", "אַף", "שָׁם", "הָאָמוּר", "כָּאן", "אָסוּר", "בַּהֲנָיָיה."]) ∧
    (benefitBar true e a = true ∧ benefitBar false e a = true ↔ e = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

end Talmud.BenefitAndTheSmallestAdmixture
