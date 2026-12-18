import VerifiedTalmud.Catalog
/-! 4a:15. Many kinds. Firstborn, tithe, Paschal. -/
namespace Talmud.ThoseLiableForPledges
open Catalog

def words : List String := ["ת\"ר", "חייבי", "הדמין", "והערכין", "החרמין", "וההקדשות", "חטאות", "ואשמות", "עולות", "ושלמים", "צדקות", "ומעשרות", "בכור", "ומעשר", "ופסח"]

abbrev kinds3445 : List String := ["monetary","valuations","dedications","consecrations"]

theorem textualCase  :
    ((words.drop 0).take 4 = ["ת\"ר", "חייבי", "הדמין", "והערכין"]) ∧
    (kinds3445.head? = some "monetary") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 3 = ["בכור", "ומעשר", "ופסח"]) ∧
    (kinds3445.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThoseLiableForPledges
