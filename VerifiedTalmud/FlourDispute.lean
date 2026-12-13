import VerifiedTalmud.Catalog
/-! 17a:4. TRANSMISSION The two reports distinguish a kernel from flour. -/
namespace Talmud.FlourDispute
open Catalog

def disputed (via source : Person) (flour : Bool) :=
  source = «rabbi-shimon-b-lakish» ∧ (via = «rabbi-yirmeyah» ∨ (via = «rav-bivi» ∧ flour = false))

theorem contrast (f : Bool) :
    (disputed «rabbi-yirmeyah» «rabbi-shimon-b-lakish» f ∧ ¬disputed «rav-bivi» «rabbi-shimon-b-lakish» f) ↔ f = true := by
  cases f <;> unfold disputed <;> decide

theorem common (f : Bool) :
    (disputed «rabbi-yirmeyah» «rabbi-shimon-b-lakish» f ∧ disputed «rav-bivi» «rabbi-shimon-b-lakish» f) ↔ f = false := by
  cases f <;> unfold disputed <;> decide

end Talmud.FlourDispute
