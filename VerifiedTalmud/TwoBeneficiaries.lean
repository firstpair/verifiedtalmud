import VerifiedTalmud.Catalog

namespace Talmud.TwoBeneficiaries
open Catalog

/- SOURCE: Ketubot 13a:12–14.
MODELING: Model the duplication objection under Asi’s interpretation. Zeiri’s reading distinguishes events, the reply distinguishes mother from daughter. Count duplication only if both dimensions coincide. -/

def firstReading (p : Person) (sameEvent : Prop) := p=«zeiri» ∧ ¬sameEvent

def test (sameEvent : Prop) (samePerson : Prop) (redundant : Prop) := redundant ↔ sameEvent ∧ samePerson

theorem twoEscapes (sameEvent : Prop) (samePerson : Prop) (redundant : Prop) : test sameEvent samePerson redundant → firstReading «zeiri» sameEvent ∨ ¬samePerson → ¬redundant := by
  unfold firstReading test at *
  grind

theorem remainingGround (sameEvent : Prop) (samePerson : Prop) (redundant : Prop) : test sameEvent samePerson redundant → sameEvent → (¬redundant ↔ ¬samePerson) := by
  unfold test at *
  grind

end Talmud.TwoBeneficiaries
