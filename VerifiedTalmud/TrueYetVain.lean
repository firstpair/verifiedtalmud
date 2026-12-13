import VerifiedTalmud.Catalog

namespace Talmud.TrueYetVain
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 3:2:8.
MODELING: Use the numerical identity as a true but vain oath alongside the reported rain case from Lakish. No inference is made that every true oath is vain. -/

def identity (trueClaim : Prop) (vain : Prop) (two : Prop) := two → trueClaim ∧ vain

def rainCase (p : Person) (vain : Prop) (rain : Prop) := p=«rabbi-shimon-b-lakish» ∧ (rain → vain)

theorem truthIsInsufficient (trueClaim : Prop) (vain : Prop) (two : Prop) (rain : Prop) : identity trueClaim vain two → rainCase «rabbi-shimon-b-lakish» vain rain → two → ¬(trueClaim → ¬vain) ∧ (rain → vain) := by
  unfold identity rainCase at *
  grind

theorem limitsOfExamples (trueClaim : Prop) (vain : Prop) (two : Prop) (rain : Prop) : identity trueClaim vain two → rainCase «rabbi-shimon-b-lakish» vain rain → ¬vain → ¬two ∧ ¬rain ∧ identity True vain two ∧ identity False vain two := by
  unfold identity rainCase at *
  grind

end Talmud.TrueYetVain
