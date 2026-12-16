import VerifiedTalmud.Catalog
/-! 3:1:1. For continuous yield the count and the day-to-day span must both be established. The count alone never cures a missing span. Count qualifying years of possession with other requirements fixed. The rain-fed field dispenses with the day-to-day condition while retaining the count. -/
namespace Talmud.ThreeYearsForContinuousAndSeasonalYield
open Catalog

def words : List String := ["משנה:", "חֶזְקַת", "הַבָּתִּים", "בּוֹרוֹת", "שִׁיחִין", "וּמְעָרוֹת", "וּמֶרְחֲצָאוֹת", "וְשׁוֹבָכוֹת", "בֵּית", "הַבַּדִּין", "בֵּית", "הַשְּׁלָחִין", "וְהָעֲבָדִים", "וְכָל", "שֶׁהוּא", "עוֹשֶׂה", "פֵירוֹת", "תָּדִיר", "חֶזְקָתָן", "שָׁלֹשׁ", "שָׁנִים", "מִיּוֹם", "לְיוֹם.", "שְׂדֵה", "הַבַּעַל", "חֶזְקָתָהּ", "שָׁלֹשׁ", "שָׁנִים", "וְאֵינָהּ", "מִיּוֹם", "לְיוֹם."]

abbrev duration996 (continuous fullSpan : Bool) (years : Nat) := 3 ≤ years ∧ (continuous = true → fullSpan = true)

theorem textualCase (y : Nat) :
    ((words.drop 13).take 10 = ["וְכָל", "שֶׁהוּא", "עוֹשֶׂה", "פֵירוֹת", "תָּדִיר", "חֶזְקָתָן", "שָׁלֹשׁ", "שָׁנִים", "מִיּוֹם", "לְיוֹם."]) ∧
    (¬ duration996 true false y ∧ (duration996 true true y ↔ 3 ≤ y)) := by
  refine ⟨by decide, ?_⟩
  simp [duration996]

theorem consequence (f : Bool) (y : Nat) :
    ((words.drop 23).take 8 = ["שְׂדֵה", "הַבַּעַל", "חֶזְקָתָהּ", "שָׁלֹשׁ", "שָׁנִים", "וְאֵינָהּ", "מִיּוֹם", "לְיוֹם."]) ∧
    (duration996 false f y ∧ ¬ duration996 true f y ↔ 3 ≤ y ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> simp [duration996]

end Talmud.ThreeYearsForContinuousAndSeasonalYield
