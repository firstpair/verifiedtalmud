import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ClodConcern
open Catalog
set_option autoImplicit false

def supply (p : Person) (c : Prop) (d i f : Nat) := p=«rabbi-yirmeyah» ∧ (f≤d ∨ (¬c ∧ f≤d+i))

def attribution10 : List String := ["תנו", "רבנן", "אין", "מעברין", "את", "השנה", "לא", "בשביעית", "ולא", "במוצאי", "שביעית", "אימתי", "רגילין", "לעבר", "ערב", "שביעית", "של", "בית", "רבן", "גמליאל", "היו", "מעברין", "במוצאי", "שביעית"]

def participant (p : Person) : Bool :=
  if p = «house-of-rabban-gamliel-intercalation» then decide ((attribution10.drop 17).take 3 = ["בית", "רבן", "גמליאל"]) else
  false

theorem diverge (d i f : Nat) : (participant «house-of-rabban-gamliel-intercalation» = true) ∧
    ((¬ supply «rabbi-yirmeyah» True d i f ∧ supply «rabbi-yirmeyah» False d i f) ↔ d<f ∧ f≤d+i) := by
  refine ⟨by decide, ?_⟩
  unfold supply at *
  grind

theorem unaffected (c : Prop) (d i f : Nat) (x : ¬ supply «rabbi-yirmeyah» c d i f) : (participant «house-of-rabban-gamliel-intercalation» = true) ∧
    ((supply «rabbi-yirmeyah» c d (i+1) f ↔ ¬c ∧ f=d+i+1)) := by
  refine ⟨by decide, ?_⟩
  unfold supply at *
  grind

end Talmud.ClodConcern
