import VerifiedTalmud.Catalog

namespace Talmud.FrankincenseBulk
open Catalog

/- SOURCE: Avodah Zarah 14a:4–5.
MODELING: Lakish limits the frankincense clause to pure material. Compare the proposed sale with the three-maneh bulk exception. Hold all other restrictions aside. -/

def restricted (p : Person) (pure : Prop) (amount : Nat) := p=«rabbi-shimon-b-lakish» ∧ (pure ∧ amount<3)

theorem criterion (pure : Prop) (amount : Nat) : restricted «rabbi-shimon-b-lakish» pure amount ∧ ¬restricted «rabbi-shimon-b-lakish» pure (amount+1) ↔ pure ∧ amount=2 := by
  unfold restricted at *
  grind

theorem consequence (pure : Prop) (amount : Nat) (h : restricted «rabbi-shimon-b-lakish» pure amount) : ¬restricted «rabbi-shimon-b-lakish» pure (amount+amount) ↔ amount=2 := by
  unfold restricted at *
  grind

end Talmud.FrankincenseBulk
