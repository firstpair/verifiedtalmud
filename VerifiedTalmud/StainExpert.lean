import VerifiedTalmud.Catalog

namespace Talmud.StainExpert
open Catalog

/- SOURCE: Niddah 13b:12–14.
MODELING: Compare the lexical scope of the Mishnah and Rabbi’s counterexample only. His speaking neighbor is a single reported example. No general ability assessment follows. -/

def neighbor (p : Person) (hears speaks : Prop) := p=rabi ∧ ¬hears ∧ speaks
def citedClass (hears speaks : Prop) := ¬hears ∧ ¬speaks

theorem disjoint (h s : Prop) (k : neighbor rabi h s) : ¬citedClass h s := by
  unfold neighbor citedClass at *
  grind

theorem merge (h s : Prop) : neighbor rabi h s ∨ citedClass h s ↔ ¬h := by
  unfold neighbor citedClass at *
  grind

end Talmud.StainExpert
