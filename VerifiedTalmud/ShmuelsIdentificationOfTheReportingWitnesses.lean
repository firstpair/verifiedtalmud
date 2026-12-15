import VerifiedTalmud.Catalog
/-! 45b:9. Hold the prior judgment and contents of the testimony fixed. Original means identity with the original pair. Compare the apparent numerical condition with the identity requirement in the answer. -/
namespace Talmud.ShmuelsIdentificationOfTheReportingWitnesses
open Catalog

def words : List String := ["מיתיבי", "כל", "מקום", "שיעידוהו", "שנים", "ויאמרו", "מעידין", "אנו", "באיש", "פלוני", "שנגמר", "דינו", "בב\"ד", "פלוני", "ופלוני", "ופלוני", "עדיו", "הרי", "זה", "יהרג", "תרגמא", "שמואל", "בהן", "הן", "עדיו"]

abbrev fits (two original : Bool) := two && original
abbrev interpreter := «shmuel-(amora)»

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 21).take 1 = ["שמואל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 4 = ["כל", "מקום", "שיעידוהו", "שנים"] ∧
     (words.drop 20).take 5 = ["תרגמא", "שמואל", "בהן", "הן", "עדיו"]) ∧
    (interpreter = «shmuel-(amora)» ∧ (fits true o = true ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (t o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 5 = ["ויאמרו", "מעידין", "אנו", "באיש", "פלוני"] ∧
     (words.drop 22).take 3 = ["בהן", "הן", "עדיו"]) ∧
    (fits t o ≠ t ↔ t = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases o <;> decide

end Talmud.ShmuelsIdentificationOfTheReportingWitnesses
