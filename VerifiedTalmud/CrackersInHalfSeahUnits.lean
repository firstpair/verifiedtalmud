import VerifiedTalmud.Catalog
/-! 5:1:9. Use half a seah as an approximate batch size following the English gloss. The calculation is exact only in the nominal units. Count one or zero half units after pairing batches. No actual batch tolerance is specified. -/
namespace Talmud.CrackersInHalfSeahUnits
open Catalog

def words : List String := ["וְהָדֵין", "נִיקּוּדִין", "כְּהָדָא", "חֲצִיי", "סְאִין."]

abbrev nominal1833 (whole halves : Nat) := 2 * whole + halves

theorem textualCase (w h n : Nat) :
    ((words.drop 0).take 5 = ["וְהָדֵין", "נִיקּוּדִין", "כְּהָדָא", "חֲצִיי", "סְאִין."]) ∧
    (nominal1833 (w+1) h = nominal1833 w (h+n) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold nominal1833
  omega

theorem consequence (a b w v : Nat) :
    ((words.drop 0).take 5 = ["וְהָדֵין", "נִיקּוּדִין", "כְּהָדָא", "חֲצִיי", "סְאִין."]) ∧
    (a ≤ 1 → b ≤ 1 → nominal1833 w a = nominal1833 v b → w = v ∧ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold nominal1833
  omega

end Talmud.CrackersInHalfSeahUnits
