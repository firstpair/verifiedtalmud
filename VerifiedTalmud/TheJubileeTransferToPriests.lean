import VerifiedTalmud.Catalog
/-! 24b:1. For the field in dispute track return to the former owners and receipt by priests in that order. Treat the two capacities as distinct destinations even if a person could hold both roles. -/
namespace Talmud.TheJubileeTransferToPriests
open Catalog

def words : List String := ["ורב", "סבר", "סוף", "סוף", "לבעלים", "מי", "קהדרא", "לכהנים", "הוא", "דנפקא", "וכהנים", "משולחן", "גבוה", "קא", "זכו"]

abbrev transfer (toPriests : Bool) := (!toPriests,toPriests)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ורב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 10 = ["ורב", "סבר", "סוף", "סוף", "לבעלים", "מי", "קהדרא", "לכהנים", "הוא", "דנפקא"]) ∧
    (transfer true = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 7).take 8 = ["לכהנים", "הוא", "דנפקא", "וכהנים", "משולחן", "גבוה", "קא", "זכו"]) ∧
    (¬ ((transfer p).1 = true ∧ (transfer p).2 = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheJubileeTransferToPriests
