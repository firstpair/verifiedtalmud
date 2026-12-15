import VerifiedTalmud.Catalog
/-! 42a:9. Mistaken paternity may conceal a paternal sister. The inputs record actual and perceived common paternity. A maternal brother may be mistaken for a paternal brother for levirate marriage. These opposite errors cannot apply to the same comparison. -/
namespace Talmud.TwoErrorsFromOneMistakenFather
open Catalog

def words : List String := ["רבא", "אמר", "גזירה", "שמא", "ישא", "את", "אחותו", "מאביו", "וייבם", "אשת", "אחיו", "מאמו"]

abbrev missedKin (actual perceived : Bool) := actual && !perceived
abbrev falseKin (actual perceived : Bool) := !actual && perceived

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 3).take 5 = ["שמא", "ישא", "את", "אחותו", "מאביו"]) ∧
    (missedKin true false = true ∧ falseKin true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 4 = ["וייבם", "אשת", "אחיו", "מאמו"]) ∧
    (falseKin false true = true ∧ (missedKin a p && falseKin a p) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

end Talmud.TwoErrorsFromOneMistakenFather
