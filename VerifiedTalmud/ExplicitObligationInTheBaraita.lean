import VerifiedTalmud.Catalog
/-! 38b:6. Model the force of Rabbi Eliezer’s reported term in this historical debate. Optional means both choices are allowed. Both readings permit performance. The textual statement supplies the distinction. -/
namespace Talmud.ExplicitObligationInTheBaraita
open Catalog

def words : List String := ["לא", "סלקא", "דעתך", "דתניא", "בהדיא", "רבי", "אליעזר", "אומר", "חובה"]

inductive Reading where | optional | duty deriving DecidableEq
abbrev compliant (r : Reading) (performed : Bool) := r = .optional ∨ performed = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 6 = ["דתניא", "בהדיא", "רבי", "אליעזר", "אומר", "חובה"]) ∧
    ((compliant .optional p ∧ ¬ compliant .duty p) ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 3 = ["לא", "סלקא", "דעתך"] ∧
     (words.drop 8).take 1 = ["חובה"]) ∧
    (compliant .optional true ∧ compliant .duty true ∧ words.getLast? = some "חובה") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExplicitObligationInTheBaraita
