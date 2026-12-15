import VerifiedTalmud.Catalog
/-! 7b:8. Consider only the impediment to protest arising from respect for Rabbi Eliezer during his life. Assume the sole barrier to restoring the particular practice is the risk of uncorrectable extension to other cases. -/
namespace Talmud.HonorAndTheRestoredPractice
open Catalog

def words : List String := ["ומשום", "כבודו", "דר\"א", "לא", "מצינן", "מחינן", "בהו", "לאחר", "פטירתו", "של", "ר\"א", "דמצינו", "מחינן", "בהו", "החזיר", "את", "הדבר", "ליושנו"]

abbrev canProtest (living : Bool) := !living
abbrev restore (risk living : Bool) := !risk || canProtest living

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 1 = ["דר\"א"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 7 = ["ומשום", "כבודו", "דר\"א", "לא", "מצינן", "מחינן", "בהו"]) ∧
    (canProtest l = false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 11 = ["לאחר", "פטירתו", "של", "ר\"א", "דמצינו", "מחינן", "בהו", "החזיר", "את", "הדבר", "ליושנו"]) ∧
    (restore r true ≠ restore r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HonorAndTheRestoredPractice
