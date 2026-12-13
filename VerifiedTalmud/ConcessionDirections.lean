import VerifiedTalmud.Catalog

namespace Talmud.ConcessionDirections
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 1:8:9.
MODELING: Test Rabbi Ila's rejection of reciprocal agreement against Rabbi Zeira's suggested one-way concession. Treat the latter as silent about the reverse. -/

def neither (p : Person) (shimonConcedes : Prop) (joshuaConcedes : Prop) := p=«rabbi-ila-jerusalem» ∧ ¬shimonConcedes ∧ ¬joshuaConcedes

def oneWay (p : Person) (shimonConcedes : Prop) := p=«rav-zera» ∧ shimonConcedes

theorem excludedArrangement (shimonConcedes : Prop) (joshuaConcedes : Prop) : ¬(neither «rabbi-ila-jerusalem» shimonConcedes joshuaConcedes ∨ oneWay «rav-zera» shimonConcedes) ↔ joshuaConcedes ∧ ¬shimonConcedes := by
  unfold neither oneWay at *
  grind

theorem exhaustionCondition (shimonConcedes : Prop) (joshuaConcedes : Prop) : ¬joshuaConcedes → (neither «rabbi-ila-jerusalem» shimonConcedes joshuaConcedes ↔ ¬oneWay «rav-zera» shimonConcedes) := by
  unfold neither oneWay at *
  grind

end Talmud.ConcessionDirections
