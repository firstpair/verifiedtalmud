import VerifiedTalmud.Catalog
/-! 1:2:1. Use a common silver unit, with appearance first and the festival sacrifice second. Each school assigns two to the item that the other values at one. If the allocations cannot be moved between offerings, each must meet the higher of the two minima. A total of three then cannot suffice for both. -/
namespace Talmud.TheReversedMinimumOfferings
open Catalog

def words : List String := ["משנה:", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "הָרְאִיָיה", "שְׁתֵּי", "כֶּסֶף", "וְהַחֲגִיגָה", "מָעָה", "כֶּסֶף.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "הָרְאִיָיה", "מָעָה", "כֶּסֶף", "וַחֲגִיגָה", "שְׁתֵּי", "כֶּסֶף:"]

abbrev minima1026 (shammai : Bool) := if shammai then (2,1) else (1,2)
abbrev enough1026 (s : Bool) (a f : Nat) := (minima1026 s).1 ≤ a ∧ (minima1026 s).2 ≤ f

theorem textualCase (s : Bool) :
    ((words.drop 1).take 9 = ["בֵּית", "שַׁמַּאי", "אוֹמְרִים", "הָרְאִיָיה", "שְׁתֵּי", "כֶּסֶף", "וְהַחֲגִיגָה", "מָעָה", "כֶּסֶף."] ∧
     (words.drop 10).take 9 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים", "הָרְאִיָיה", "מָעָה", "כֶּסֶף", "וַחֲגִיגָה", "שְׁתֵּי", "כֶּסֶף:"]) ∧
    ((minima1026 s).1 + (minima1026 s).2 = 3 ∧ (minima1026 s).1 = (minima1026 (!s)).2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a f : Nat) :
    ((words.drop 10).take 9 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים", "הָרְאִיָיה", "מָעָה", "כֶּסֶף", "וַחֲגִיגָה", "שְׁתֵּי", "כֶּסֶף:"]) ∧
    (enough1026 true a f ∧ enough1026 false a f ↔ 2 ≤ a ∧ 2 ≤ f ∧ 4 ≤ a + f) := by
  refine ⟨by decide, ?_⟩
  simp [enough1026, minima1026] <;> omega

end Talmud.TheReversedMinimumOfferings
