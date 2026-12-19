import VerifiedTalmud.Catalog
/-! 2b:1. The instruction to fence is repeated after a new breach. In the case cited, keep a positive crop loss fixed and test abandonment together with failure to repair. Assume the vineyard owner received notice, gave up repairing, and the grain became prohibited. In this simple compensation model only the neighbor’s established loss is assessed. -/
namespace Talmud.AbandoningTheVineyardFence
open Catalog

def words : List String := ["נתיאש", "הימנה", "ולא", "גדרה", "ה\"ז", "קידש", "וחייב", "באחריותה"]

def context2ap6 : List String := ["גמ׳", "סברוה", "מאי", "מחיצה", "גודא", "כדתניא", "מחיצת", "הכרם", "שנפרצה", "אומר", "לו", "גדור", "חזרה", "ונפרצה", "אומר", "לו", "גדור"]
def forLoss (abandoned repaired : Bool) (loss : Nat) := if abandoned && !repaired then loss else 0

theorem textualCase (neglected fixed : Bool) :
    ((words.drop 0).take 4 = ["נתיאש", "הימנה", "ולא", "גדרה"]) ∧
    (((context2ap6.drop 6).take 6 = ["מחיצת", "הכרם", "שנפרצה", "אומר", "לו", "גדור"] ∧ (context2ap6.drop 12).take 5 = ["חזרה", "ונפרצה", "אומר", "לו", "גדור"]) ∧ (forLoss neglected fixed 1 = 1 ↔ neglected = true ∧ fixed = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases neglected <;> cases fixed <;> decide

theorem consequence (loss : Nat) :
    ((words.drop 4).take 4 = ["ה\"ז", "קידש", "וחייב", "באחריותה"]) ∧
    (((context2ap6.drop 6).take 6 = ["מחיצת", "הכרם", "שנפרצה", "אומר", "לו", "גדור"] ∧ (context2ap6.drop 12).take 5 = ["חזרה", "ונפרצה", "אומר", "לו", "גדור"]) ∧ (forLoss true false loss = loss ∧ forLoss true true loss = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [forLoss]

end Talmud.AbandoningTheVineyardFence
