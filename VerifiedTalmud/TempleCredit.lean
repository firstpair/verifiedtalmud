import VerifiedTalmud.Catalog

namespace Talmud.TempleCredit
open Catalog

/- SOURCE: Menachot 110a:11–13.
MODELING: One of the common offerings. Compare Lakish’s as-if credit with Rava’s absence of need, without imposing any equivalence between those consequences. -/

def credit (p : Person) (study : Prop) (credited : Prop) := p=«rabbi-shimon-b-lakish» ∧ (study → credited)

def noNeed (p : Person) (study : Prop) (needed : Prop) := p=rava ∧ (study → ¬needed)

theorem bridgeNeeded (study : Prop) (credited : Prop) (needed : Prop) : credit «rabbi-shimon-b-lakish» study credited → (credited → ¬needed) → noNeed rava study needed := by
  unfold credit noNeed at *
  grind

theorem independentClaims (study : Prop) (credited : Prop) (needed : Prop) : study → (noNeed rava study needed ∧ ¬credit «rabbi-shimon-b-lakish» study credited ↔ ¬credited ∧ ¬needed) := by
  unfold credit noNeed at *
  grind

end Talmud.TempleCredit
