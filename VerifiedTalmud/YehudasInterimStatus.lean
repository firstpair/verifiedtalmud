import VerifiedTalmud.Catalog
import VerifiedTalmud.SecludedAfterTheConditionalBill
/-! 73a:21. Join the question to the first four words of 73b. The interval is after delivery and before fulfillment of the condition. The second opinion on 73b leaves the status uncertain. False records absence of this definite interim classification, without affirming a completed divorce. -/
namespace Talmud.YehudasInterimStatus
open Catalog

def words : List String := ["מה", "היא", "באותן", "הימים", "רבי", "יהודה", "אומר"]

abbrev definite1336 := Talmud.SecludedAfterTheConditionalBill.interimMarried
abbrev answer1336 := Talmud.SecludedAfterTheConditionalBill.paragraph1.take 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["מה", "היא", "באותן", "הימים", "רבי", "יהודה", "אומר"]) ∧
    (answer1336 = ["כאשת","איש","לכל","דבריה"] ∧ definite1336 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 3 = ["רבי", "יהודה", "אומר"]) ∧
    (definite1336 false t ≠ definite1336 true t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.YehudasInterimStatus
