import VerifiedTalmud.Catalog
/-! 5b:27. The instruction mentioning Benaiah places the anointing at Gihon. Model the spring requirement, leaving the stated wish for continuity as a rationale. The rule constrains the location if an anointing occurs. Both choices about holding the ceremony satisfy the condition at a spring. -/
namespace Talmud.TheSpringAndTheWishForContinuity
open Catalog

def words : List String := ["ת\"ר", "אין", "מושחין", "את", "המלכים", "אלא", "על", "המעיין", "כדי", "שתימשך", "מלכותן", "שנאמ'", "(מלכים", "א", "א,", "לג-לד)", "ויאמר", "המלך", "(אל", "בניהו)", "וגו'", "והורדתם", "אותו", "על", "גיחון", "(וגו')", "ומשח", "אותו", "שם"]

abbrev follows108 (anoint atSpring : Bool) := !anoint || atSpring

def inPassage (p : Person) : Bool :=
  if p = «beniyahu» then decide ((words.drop 19).take 1 = ["בניהו)"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «beniyahu» = true ∧
     (words.drop 1).take 7 = ["אין", "מושחין", "את", "המלכים", "אלא", "על", "המעיין"] ∧
     (words.drop 21).take 4 = ["והורדתם", "אותו", "על", "גיחון"] ∧
     (words.drop 26).take 3 = ["ומשח", "אותו", "שם"]) ∧
    (follows108 true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «beniyahu» = true ∧
     (words.drop 5).take 6 = ["אלא", "על", "המעיין", "כדי", "שתימשך", "מלכותן"] ∧
     (words.drop 26).take 3 = ["ומשח", "אותו", "שם"]) ∧
    (follows108 a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheSpringAndTheWishForContinuity
