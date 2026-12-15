import VerifiedTalmud.Catalog
/-! 45b:16. Compare the duty derived here alone. Renamed means the derogatory renaming in the aligned text. Rabbi Eliezer takes the phrase to require removing remaining traces. Hold the initial removal fixed. -/
namespace Talmud.TwoReadingsOfDestroyTheirName
open Catalog

def words : List String := ["ורבנן", "ההוא", "לכנות", "לה", "שם", "דתניא", "ר\"א", "אומר", "מנין", "לעוקר", "עבודת", "כוכבים", "שצריך", "לשרש", "אחריה", "ת\"ל", "ואבדתם", "את", "שמם"]

abbrev complies (rabbis renamed tracesRemoved : Bool) := if rabbis then renamed else tracesRemoved

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 1 = ["ר\"א"]) else
  false

theorem textualCase (n t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 3 = ["לכנות", "לה", "שם"] ∧
     (words.drop 6).take 9 = ["ר\"א", "אומר", "מנין", "לעוקר", "עבודת", "כוכבים", "שצריך", "לשרש", "אחריה"]) ∧
    ((complies true n t = true ∧ complies false n t = false) ↔ n = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases t <;> decide

theorem consequence (n t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 7 = ["שצריך", "לשרש", "אחריה", "ת\"ל", "ואבדתם", "את", "שמם"]) ∧
    (complies true n t = complies false n t ↔ n = t) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases t <;> decide

end Talmud.TwoReadingsOfDestroyTheirName
