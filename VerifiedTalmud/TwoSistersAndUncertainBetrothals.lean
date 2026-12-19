import VerifiedTalmud.Catalog
/-! 2:8:1. Each of the two assignments of the sisters remains possible. For one man, issuing documents to both women is necessary for coverage of both assignments. Applying that twice gives four documents. Count prescribed acts of ḥalitza in the two family patterns before any premature marriage. The second brother in one family allows a levirate marriage there following release, reducing the count by one. -/
namespace Talmud.TwoSistersAndUncertainBetrothals
open Catalog

def words : List String := ["משנה:", "שְׁנַיִם", "שֶׁקִידְּשׁוּ", "שְׁתֵּי", "אֲחָיוֹת", "זֶה", "אֵינוֹ", "יוֹדֵעַ", "אֵיזוֹ", "קִידֵּשׁ", "וְזֶה", "אֵינוֹ", "יוֹדֵעַ", "אֵיזוֹ", "קִידֵּשׁ.", "זֶה", "נוֹתֵן", "שְׁנֵי", "גִיטִּין", "וְזֶה", "נוֹתֵן", "שְׁנֵי", "גִיטִּין.", "מֵתוּ", "לָזֶה", "אָח", "וְלָזֶה", "אָח", "זֶה", "חוֹלֵץ", "לִשְׁתֵּיהֶן", "וְזֶה", "חוֹלֵץ", "לִשְׁתֵּיהֶן.", "לָזֶה", "אֶחָד", "וְלָזֶה", "שְׁנַיִם.", "הַיָּחִיד", "חוֹלֵץ", "לִשְׁתֵּיהֶן", "וְהַשְׁנַיִים", "אֶחָד", "חוֹלֵץ", "וְאֶחָד", "מְיַיבֶּם.", "קָדְמוּ", "וְכָנְסוּ", "אֵין", "מוֹצִיאִין", "מִיָּדָן."]

def covers (first second : Bool) := first && second
def releases (brothers : Nat) := if brothers = 1 then 2 else 1

theorem textualCase (a b : Bool) :
    ((words.drop 5).take 10 = ["זֶה", "אֵינוֹ", "יוֹדֵעַ", "אֵיזוֹ", "קִידֵּשׁ", "וְזֶה", "אֵינוֹ", "יוֹדֵעַ", "אֵיזוֹ", "קִידֵּשׁ."] ∧
     (words.drop 15).take 8 = ["זֶה", "נוֹתֵן", "שְׁנֵי", "גִיטִּין", "וְזֶה", "נוֹתֵן", "שְׁנֵי", "גִיטִּין."]) ∧
    ((covers a b = true ↔ a = true ∧ b = true) ∧ (2*2 : Nat) = 4) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    ((words.drop 28).take 6 = ["זֶה", "חוֹלֵץ", "לִשְׁתֵּיהֶן", "וְזֶה", "חוֹלֵץ", "לִשְׁתֵּיהֶן."] ∧
     (words.drop 38).take 8 = ["הַיָּחִיד", "חוֹלֵץ", "לִשְׁתֵּיהֶן", "וְהַשְׁנַיִים", "אֶחָד", "חוֹלֵץ", "וְאֶחָד", "מְיַיבֶּם."]) ∧
    (releases 1 + releases 1 = 4 ∧ releases 1 + releases 2 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoSistersAndUncertainBetrothals
