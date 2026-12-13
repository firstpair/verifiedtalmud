import VerifiedTalmud.Catalog

namespace Talmud.PluralDebt
open Catalog

/- SOURCE: Bava Metzia 4b:1–3.
MODELING: Test the inference from the three-dinar case by comparing two possible Shimon ben Elazar schedules at two and three. The second is the Gemara’s counterreading, not a decision. -/

def inferred (p : Person) (admitted : Nat) := p=«rabbi-shimon-b-elazar» ∧ admitted=3

def alternative (p : Person) (admitted : Nat) := p=«rabbi-shimon-b-elazar» ∧ (admitted=2 ∨ admitted=3)

theorem unidentifiedCase (admitted : Nat) : alternative «rabbi-shimon-b-elazar» admitted ∧ ¬inferred «rabbi-shimon-b-elazar» admitted ↔ admitted=2 := by
  unfold inferred alternative at *
  grind

theorem excessAdmission (admitted : Nat) : alternative «rabbi-shimon-b-elazar» admitted → (inferred «rabbi-shimon-b-elazar» admitted ↔ 2<admitted) := by
  unfold inferred alternative at *
  grind

end Talmud.PluralDebt
