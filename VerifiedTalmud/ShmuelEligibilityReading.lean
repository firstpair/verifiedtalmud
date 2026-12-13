import VerifiedTalmud.Catalog
/-! 59b:7. Model only the two requirements relevant to the objection. An actual case would require an incumbent. A statement of eligibility does not. Compare an eligible and an ineligible candidate under the same assumption about the office. They yield indistinguishable realization tests exactly when there is no incumbent. -/
namespace Talmud.ShmuelEligibilityReading
open Catalog

def words : List String := ["כי", "אתא", "רב", "דימי", "אמר", "מעשה", "בריבה", "אחת", "בהיתלו", "שהיתה", "מכבדת", "את", "הבית", "ורבעה", "כלב", "כופרי", "מאחריה", "והכשירה", "רבי", "לכהונה", "אמר", "שמואל", "ולכהן", "גדול", "בימי", "רבי", "כהן", "גדול", "מי", "הוה", "אלא", "ראויה", "לכהן", "גדול"]

abbrev realized (eligible incumbent : Bool) := eligible = true ∧ incumbent = true

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 3).take 1 = ["דימי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 21).take 1 = ["שמואל"]) else
  false

theorem textualCase (eligible incumbent : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 3 = ["והכשירה", "רבי", "לכהונה"] ∧
     (words.drop 20).take 4 = ["אמר", "שמואל", "ולכהן", "גדול"] ∧
     (words.drop 30).take 4 = ["אלא", "ראויה", "לכהן", "גדול"]) ∧
    ((eligible = true ∧ ¬ realized eligible incumbent) ↔ eligible = true ∧ incumbent = false) := by
  refine ⟨by decide, ?_⟩
  cases eligible <;> cases incumbent <;> decide

theorem consequence (incumbent : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 6 = ["בימי", "רבי", "כהן", "גדול", "מי", "הוה"] ∧
     (words.drop 30).take 4 = ["אלא", "ראויה", "לכהן", "גדול"]) ∧
    ((realized true incumbent ↔ realized false incumbent) ↔ incumbent = false) := by
  refine ⟨by decide, ?_⟩
  cases incumbent <;> decide

end Talmud.ShmuelEligibilityReading
