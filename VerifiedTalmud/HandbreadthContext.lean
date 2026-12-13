import VerifiedTalmud.Catalog

namespace Talmud.HandbreadthContext
open Catalog

/- SOURCE: Berakhot 24a:15–16.
MODELING: In the objection test reading a handbreadth threshold as necessary in the looking context despite Sheshet's smaller example. Do not transfer it to recitation. -/

def smallCase (p : Person) (small : Prop) (barred : Prop) := p=«rav-sheshet» ∧ small ∧ barred

def minimum (small : Prop) (barred : Prop) := barred → ¬small

theorem counterexample (small : Prop) (barred : Prop) : smallCase «rav-sheshet» small barred → ¬minimum small barred := by
  unfold smallCase minimum at *
  grind

theorem scopeOfRepair (small : Prop) (barred : Prop) : smallCase «rav-sheshet» small barred → ∀ applies : Prop, ((applies ∧ barred → ¬small) ↔ ¬applies) := by
  unfold smallCase at *
  grind

end Talmud.HandbreadthContext
