import VerifiedTalmud.Catalog
/-! 31b:1. Rava reports agreement on the one-sided contingency. Model the two stated positions with and without a refund condition. Without assigning either position to a particular sage, compare the two outcomes for the cases under discussion. -/
namespace Talmud.ContingencyAndRefundDispute
open Catalog

def words : List String := ["רבא", "אמר", "דכולי", "עלמא", "צד", "אחד", "ברבית", "אסור", "והכא", "ברבית", "על", "מנת", "להחזיר", "איכא", "בינייהו", "מר", "סבר", "אסור", "ומר", "סבר", "מותר:"]

def forbids (strict refund : Bool) := strict || !refund

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (strict : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 6 = ["דכולי", "עלמא", "צד", "אחד", "ברבית", "אסור"] ∧
     (words.drop 9).take 4 = ["ברבית", "על", "מנת", "להחזיר"]) ∧
    (forbids strict false = true) := by
  refine ⟨by decide, ?_⟩
  cases strict <;> decide

theorem consequence (refund : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 6 = ["מר", "סבר", "אסור", "ומר", "סבר", "מותר:"]) ∧
    (forbids true refund ≠ forbids false refund ↔ refund = true) := by
  refine ⟨by decide, ?_⟩
  cases refund <;> decide

end Talmud.ContingencyAndRefundDispute
