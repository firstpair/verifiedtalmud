import VerifiedTalmud.Catalog
/-! 1:4:2. Treat the two hairs as a threshold in this discussion of minors. A request is distinct from taking collateral. Count only qualifying signs and keep the other conditions fixed. -/
namespace Talmud.RequestingTheShekelFromAMinor
open Catalog

def words : List String := ["הלכה:", "אַף", "עַל", "פִּי", "שֶׁאָמְרוּ", "כול׳.", "הָא", "לִתְבּוֹעַ", "אֵינָן", "תּוֹבְעִין.", "הָכָא", "אַתְּ", "אָמַר.", "תּוֹבְעִין.", "וְהָכָא", "אַתְּ", "אָמַר.", "אֵין", "תּוֹבְעִין", "כָּאן", "בְּשֶׁהֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת", "וְכָאן", "בְּשֶׁלֹּא", "הֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת."]

abbrev request1191 (signs : Nat) := 2 ≤ signs

theorem textualCase (n : Nat) :
    ((words.drop 13).take 15 = ["תּוֹבְעִין.", "וְהָכָא", "אַתְּ", "אָמַר.", "אֵין", "תּוֹבְעִין", "כָּאן", "בְּשֶׁהֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת", "וְכָאן", "בְּשֶׁלֹּא", "הֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת."]) ∧
    (¬ request1191 n ↔ n = 0 ∨ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold request1191
  omega

theorem consequence (n : Nat) :
    ((words.drop 19).take 9 = ["כָּאן", "בְּשֶׁהֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת", "וְכָאן", "בְּשֶׁלֹּא", "הֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת."]) ∧
    ((¬ request1191 n ∧ request1191 (n+1)) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold request1191
  omega

end Talmud.RequestingTheShekelFromAMinor
