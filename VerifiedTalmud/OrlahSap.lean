import VerifiedTalmud.Catalog
/-! Jerusalem Orlah 1:5:1. Compare the unqualified prohibition
on curdling with sap and the distinction reported by Rabbi Yehoshua.
The universe is limited to the three sources of sap named here. -/
namespace Talmud.OrlahSap
open Catalog

inductive Origin where | leaf | root | unripe
open Origin
def bars (p : Person) (o : Origin) := p = «rabbi-eliezer-b-hyrcanus» ∨ (p = «rabbi-yehoshua-b-hananyah» ∧ o = unripe)
theorem separate (o : Origin) : bars «rabbi-eliezer-b-hyrcanus» o ∧ ¬bars «rabbi-yehoshua-b-hananyah» o ↔ o = leaf ∨ o = root := by
  cases o <;> simp [bars,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide]
theorem both (o : Origin) : bars «rabbi-eliezer-b-hyrcanus» o ∧ bars «rabbi-yehoshua-b-hananyah» o ↔ o = unripe := by
  simp [bars,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide]
theorem distinguish (p : Person) (h : bars p unripe) :
    (¬bars p leaf ∧ ¬bars p root) ↔ p = «rabbi-yehoshua-b-hananyah» := by
  have : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold bars at *
  grind
theorem insufficient : ¬∀ p q, bars p unripe → bars q unripe → p=q := by
  intro h
  have := h «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» (by simp [bars]) (by simp [bars])
  exact (show «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» by decide) this

end Talmud.OrlahSap
