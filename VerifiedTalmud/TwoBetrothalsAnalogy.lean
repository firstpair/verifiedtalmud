import VerifiedTalmud.Catalog
/-! 70b:1. The initial analogy, before the next paragraph tests its range. -/
namespace Talmud.TwoBetrothalsAnalogy
open Catalog

def words : List String := ["מקיש", "קודמי", "הויה", "שניה", "לקודמי", "הויה", "ראשונה", "מה", "קודמי", "הויה", "ראשונה", "אב", "מיפר", "לחודיה", "אף", "קודמי", "הויה", "שניה", "אב", "מיפר", "לחודיה"]

def alike (first second : Prop) := first ↔ second

theorem transfer (first second : Prop) (h : alike first second) (hf : first) :
    ((words.drop 0).take 7 = ["מקיש", "קודמי", "הויה", "שניה", "לקודמי", "הויה", "ראשונה"] ∧
     (words.drop 14).take 7 = ["אף", "קודמי", "הויה", "שניה", "אב", "מיפר", "לחודיה"]) ∧
    (second) := by
  refine ⟨by decide, ?_⟩
  exact h.mp hf

theorem countercase (first second : Prop) (hf : first) (hs : ¬ second) :
    ((words.drop 7).take 7 = ["מה", "קודמי", "הויה", "ראשונה", "אב", "מיפר", "לחודיה"]) ∧
    (¬ alike first second) := by
  refine ⟨by decide, ?_⟩
  exact fun h => hs (h.mp hf)

end Talmud.TwoBetrothalsAnalogy
