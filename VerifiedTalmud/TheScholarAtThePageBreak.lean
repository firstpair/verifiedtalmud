import VerifiedTalmud.Catalog
import VerifiedTalmud.ShemaAgainOnTheBed
import VerifiedTalmud.OneVerseOfMercyAtBedtime
/-! 4b:28. Read the introduction with the scholar exception at 5a:1 and the general rule at 4b:27. Fix earlier synagogue recital and bedtime. The earlier rule calls for Shema, while the exemption removes even the minimum in the first reading. Compare the two readings of the continuation. A single verse of mercy in the scholar’s case need not be the full Shema. -/
namespace Talmud.TheScholarAtThePageBreak
open Catalog

def words : List String := ["אמר", "רב", "נחמן"]

abbrev general1319 := Talmud.ShemaAgainOnTheBed.mustRecite
abbrev minimum1319 := Talmud.OneVerseOfMercyAtBedtime.mustSayVerse

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "נחמן"]) ∧
    (general1319 true true ≠ minimum1319 s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 1).take 2 = ["רב", "נחמן"]) ∧
    (minimum1319 s true ≠ minimum1319 s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheScholarAtThePageBreak
