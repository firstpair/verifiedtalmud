import VerifiedTalmud.Catalog
/-! 1:3:1. Count three half-terms and round to whole vows. At the ordinary thirty days per term this gives sixty days. The unit rounded is now a day. With twenty-four hours per day the thirty-day example gives thirty-one days. -/
namespace Talmud.CountingVowsOrRoundingDays
open Catalog

def words : List String := ["משנה:", "סְתָם", "נְזִירוּת", "שְׁלֹשִׁים", "יוֹם.", "אָמַר", "הֲרֵינִי", "נָזִיר", "אַחַת", "גְּדוֹלָה", "הֲרֵינִי", "נָזִיר", "אַחַת", "קְטַנָּה", "אֲפִילוּ", "מִכָּאן", "וְעַד", "סוֹף", "הָעוֹלָם", "נָזִיר", "שְׁלֹשִׁים", "יוֹם.", "הֲרֵינִי", "נָזִיר", "יוֹם", "אֶחָד", "הֲרֵינִי", "נָזִיר", "שָׁעָה", "אַחַת", "הֲרֵינִי", "נָזִיר", "אַחַת", "וּמֶחֱצָה", "הֲרֵי", "זֶה", "נָזִיר", "שְׁתַּיִם.", "הֲרֵינִי", "נָזִיר", "שְׁלֹשִׁים", "יוֹם", "וְשָׁעָה", "אַחַת", "נָזִיר", "שְׁלֹשִׁים", "וְאֶחָד", "יוֹם", "שֶׁאֵין", "נוֹזְרִין", "לְשָׁעוֹת."]

abbrev terms399 (halfTerms : Nat) := (halfTerms+1)/2
abbrev days399 (hours : Nat) := (hours+23)/24

theorem textualCase  :
    ((words.drop 30).take 8 = ["הֲרֵינִי", "נָזִיר", "אַחַת", "וּמֶחֱצָה", "הֲרֵי", "זֶה", "נָזִיר", "שְׁתַּיִם."]) ∧
    (terms399 3 = 2 ∧ 30 * terms399 3 = 60) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 38).take 10 = ["הֲרֵינִי", "נָזִיר", "שְׁלֹשִׁים", "יוֹם", "וְשָׁעָה", "אַחַת", "נָזִיר", "שְׁלֹשִׁים", "וְאֶחָד", "יוֹם"]) ∧
    (days399 (24*n+1) = n+1 ∧ days399 (24*30+1) = 31) := by
  refine ⟨by decide, ?_⟩
  unfold days399
  omega

end Talmud.CountingVowsOrRoundingDays
