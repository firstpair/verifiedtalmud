import VerifiedTalmud.Catalog
/-! 2:4:1. Model closeness with an unspecified tolerance. Assume equal furrow widths and read both criteria as minimums in the same units. If the yoke is wider, the disagreement is confined to widths from three furrows up to the yoke, excluding the upper endpoint. No measured conversion is asserted. -/
namespace Talmud.ThreeFurrowsAndTheSharonYoke
open Catalog

def words : List String := ["משנה:", "הָרוֹצֶה", "לַעֲשׂוֹת", "שָׂדֵהוּ", "מֵשָׁר", "מֵשָׁר", "מִכָּל", "מִין", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "שְׁלֹשָׁה", "תְלָמִין", "שֶׁל", "פָּתִיחַ.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "מְלוֹא", "הָעוֹל", "הַשָּׁרוֹנִי.", "וּקְרוֹבִים", "דִּבְרֵי", "אֵלּוּ", "לִהְיוֹת", "כְּדִבְרֵי", "אֵלּוּ."]

abbrev near1092 (f y tolerance : Nat) := 3*f ≤ y + tolerance ∧ y ≤ 3*f + tolerance

theorem textualCase (f y t w : Nat) :
    ((words.drop 8).take 19 = ["בֵּית", "שַׁמַּאי", "אוֹמְרִים", "שְׁלֹשָׁה", "תְלָמִין", "שֶׁל", "פָּתִיחַ.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "מְלוֹא", "הָעוֹל", "הַשָּׁרוֹנִי.", "וּקְרוֹבִים", "דִּבְרֵי", "אֵלּוּ", "לִהְיוֹת", "כְּדִבְרֵי", "אֵלּוּ."]) ∧
    (near1092 f y t → (3*f ≤ w → y ≤ w+t) ∧ (y ≤ w → 3*f ≤ w+t)) := by
  refine ⟨by decide, ?_⟩
  unfold near1092
  omega

theorem consequence (f y w : Nat) :
    ((words.drop 21).take 6 = ["וּקְרוֹבִים", "דִּבְרֵי", "אֵלּוּ", "לִהְיוֹת", "כְּדִבְרֵי", "אֵלּוּ."]) ∧
    (3*f ≤ y → (¬ (3*f ≤ w ↔ y ≤ w) ↔ 3*f ≤ w ∧ w < y)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeFurrowsAndTheSharonYoke
