import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MergedCourtyard
open Catalog

/- SOURCE: Eruvin 73a:10–12.
MODELING: Contrast a pooled contribution with the individual contributions in Rabba's reply about brothers taking their eruv elsewhere with outsiders present. Generalize the five-person count to a positive group and count portions. -/

def pooled (p : Person) (stock : Nat) := p=«rabbah-b-nachmani» ∧ 1≤stock

def individual (p : Person) (members : Nat) (stock : Nat) := p=«rabbah-b-nachmani» ∧ members≤stock

def attribution10 : List String := ["בעא", "מיניה", "אביי", "מרבה", "חמשה", "שגבו", "את", "עירובן", "כשמוליכין", "את", "עירובן", "למקום", "אחר", "עירוב", "אחד", "לכולן", "או", "צריכין", "עירוב", "לכל", "אחד", "ואחד", "אמר", "ליה", "עירוב", "אחד", "לכולן"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution10.drop 2).take 1 = ["אביי"]) else
  false

theorem rangeFavoringPooling (stock : Nat) : (participant «abaye» = true) ∧
    (pooled «rabbah-b-nachmani» stock ∧ ¬individual «rabbah-b-nachmani» 5 stock ↔ 1≤stock ∧ stock≤4) := by
  refine ⟨by decide, ?_⟩
  unfold pooled individual at *
  grind

theorem whenRequirementsCoincide (members : Nat) : (participant «abaye» = true) ∧
    (0<members → ((∀ available : Nat, pooled «rabbah-b-nachmani» available ↔ individual «rabbah-b-nachmani» members available) ↔ members=1)) := by
  refine ⟨by decide, ?_⟩
  unfold pooled individual
  intro h
  constructor
  · intro h₁
    have := h₁ 1
    grind
  · grind

end Talmud.MergedCourtyard
