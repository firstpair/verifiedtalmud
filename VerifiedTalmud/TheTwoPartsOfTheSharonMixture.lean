import VerifiedTalmud.Catalog
/-! 20b:24. The abbreviated lemma is expanded in the aligned gloss as two parts water and one part Sharon wine. Use equal volume units and require a positive wine amount. The two-to-one proportion uniquely fixes both component volumes given their sum. The following baraita compares wine types separately. -/
namespace Talmud.TheTwoPartsOfTheSharonMixture
open Catalog

def words : List String := ["וכמזוג", "שני", "חלקים", "כו'", "תנא"]

abbrev ratio181 (water wine : Nat) := 0 < wine ∧ water = 2*wine

theorem textualCase (w v : Nat) :
    ((words.drop 0).take 4 = ["וכמזוג", "שני", "חלקים", "כו'"]) ∧
    (ratio181 w v → w+v = 3*v ∧ v < w) := by
  refine ⟨by decide, ?_⟩
  unfold ratio181
  omega

theorem consequence (a b c d : Nat) :
    ((words.drop 0).take 5 = ["וכמזוג", "שני", "חלקים", "כו'", "תנא"]) ∧
    (ratio181 a b → ratio181 c d → a+b = c+d → a = c ∧ b = d) := by
  refine ⟨by decide, ?_⟩
  unfold ratio181
  omega

end Talmud.TheTwoPartsOfTheSharonMixture
