import VerifiedTalmud.Catalog
/-! 3:8:1. INTERPRETATION Separate the visible gesture from the two conditions supplied by the Mishnah. -/
namespace Talmud.RaisedHands
open Catalog

def prevail (p : Person) (_raised looking intent : Bool) :=
  p = «moses» ∧ looking = true ∧ intent = true

theorem gesture (l i : Bool) : prevail «moses» true l i ↔ prevail «moses» false l i := by
  unfold prevail; simp

theorem insufficient (h l i : Bool) : ¬prevail «moses» h l i ↔ l = false ∨ i = false := by
  cases l <;> cases i <;> simp [prevail]

theorem contrast : ¬prevail «moses» true true false ∧ prevail «moses» true true true := by
  simp [prevail]

end Talmud.RaisedHands
