import VerifiedTalmud.Catalog
/-! 48a:12. The final five words introduce the dispute continued on 48b. Both parental terms have their own object marker. In the continuation Rabbi Eliezer reads the parents literally. Rabbi Akiva reads the pair as a reference to the worship being left behind. -/
namespace Talmud.TwoReadingsOfTheCaptivesParents
open Catalog

def words : List String := ["ת\"ר", "(דברים", "כא,", "יג)", "ובכתה", "את", "אביה", "ואת", "אמה"]

abbrev referents314 (literalReading : Bool) := if literalReading then ("father","mother") else ("former worship","former worship")

theorem textualCase  :
    ((words.drop 4).take 5 = ["ובכתה", "את", "אביה", "ואת", "אמה"]) ∧
    (words.drop 4 = ["ובכתה","את","אביה","ואת","אמה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    ((words.drop 5).take 4 = ["את", "אביה", "ואת", "אמה"]) ∧
    ((referents314 l).1 ≠ (referents314 l).2 ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TwoReadingsOfTheCaptivesParents
