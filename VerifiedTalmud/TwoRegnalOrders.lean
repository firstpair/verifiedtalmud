import VerifiedTalmud.Catalog

namespace Talmud.TwoRegnalOrders
open Catalog

/- SOURCE: Jerusalem Talmud Rosh Hashanah 1:1:4.
MODELING: Jonah’s documents have the same stated regnal year. Use ordinal month positions within an ordinary twelve-month year, starting at one. -/

def dates (p : Person) (year : Nat) (loan : Nat) (sale : Nat) (nisan : Prop) := p=«rabbi-yonah» ∧ (nisan → loan=12*year+2 ∧ sale=12*year+8) ∧ (¬nisan → loan=12*year+8 ∧ sale=12*year+2)

theorem recoverConvention (year : Nat) (loan : Nat) (sale : Nat) (nisan : Prop) : dates «rabbi-yonah» year loan sale nisan → (loan<sale ↔ nisan) ∧ (sale<loan ↔ ¬nisan) := by
  unfold dates at *
  by_cases nisan <;> grind

theorem separationInvariant (year : Nat) (loan : Nat) (sale : Nat) (nisan : Prop) : dates «rabbi-yonah» year loan sale nisan → loan+6=sale ∨ sale+6=loan := by
  unfold dates at *
  by_cases nisan <;> grind

end Talmud.TwoRegnalOrders
