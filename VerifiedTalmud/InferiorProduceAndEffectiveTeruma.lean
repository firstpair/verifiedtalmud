import VerifiedTalmud.Catalog
/-! 89b:2. Hold the underlying case fixed. Track validity, compliance with the quality requirement and the additional separation independently. Apply Rabbi Elai’s example to the distinction between validity and selecting the best. The additional separation belongs to the surrounding case. -/
namespace Talmud.InferiorProduceAndEffectiveTeruma
open Catalog

def words : List String := ["שאני", "הכא", "דמדאורייתא", "תרומה", "מעלייתא", "היא", "כדרבי", "אלעאי", "דא\"ר", "אלעאי", "מנין", "לתורם", "מן", "הרעה", "על", "היפה", "שתרומתו", "תרומה", "דכתיב", "(במדבר", "יח,", "לב)", "ולא", "תשאו", "עליו", "חטא", "בהרימכם", "את", "חלבו", "ממנו"]

abbrev statuses (inferior repeatRequired : Bool) := (true, !inferior, repeatRequired)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((words.drop 6).take 2 = ["כדרבי", "אלעאי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 0).take 6 = ["שאני", "הכא", "דמדאורייתא", "תרומה", "מעלייתא", "היא"]) ∧
    ((statuses true r).1 = true ∧ (statuses true r).2.2 = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 10).take 8 = ["מנין", "לתורם", "מן", "הרעה", "על", "היפה", "שתרומתו", "תרומה"] ∧
     (words.drop 22).take 8 = ["ולא", "תשאו", "עליו", "חטא", "בהרימכם", "את", "חלבו", "ממנו"]) ∧
    ((statuses true true).1 = (statuses false false).1 ∧ (statuses true true).2.1 ≠ (statuses false false).2.1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InferiorProduceAndEffectiveTeruma
