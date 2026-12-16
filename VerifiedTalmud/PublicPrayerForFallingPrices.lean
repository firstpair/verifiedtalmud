import VerifiedTalmud.Catalog
/-! 91a:5. The list records ordinary days and Shabbat as occasions for public prayer over the specified commercial distress. True denotes Shabbat. The passage says even on that day without specifying a price threshold here. -/
namespace Talmud.PublicPrayerForFallingPrices
open Catalog

def words : List String := ["ת\"ר", "מתריעין", "על", "פרקמטיא", "ואפי'", "בשבת"]

abbrev occasions379 := [false,true]

theorem textualCase  :
    ((words.drop 0).take 4 = ["ת\"ר", "מתריעין", "על", "פרקמטיא"]) ∧
    (false ∈ occasions379) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 4).take 2 = ["ואפי'", "בשבת"]) ∧
    (s ∈ occasions379) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PublicPrayerForFallingPrices
