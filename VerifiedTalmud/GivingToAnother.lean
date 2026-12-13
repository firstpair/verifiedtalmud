import VerifiedTalmud.Catalog

namespace Talmud.GivingToAnother
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 2:1:12.
MODELING: Compare the two directions for the coin where she receives nothing. Use Rabbi Yohanan's account of charitable benefit. Only these two instructions are covered. -/

def instructions (charity : Prop) (water : Prop) (received : Prop) := (charity ∨ water) ∧ ¬(charity ∧ water) ∧ ¬received

def account (p : Person) (charity : Prop) (water : Prop) (bound : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (charity → bound) ∧ (water → ¬bound)

theorem indirectConsideration (charity : Prop) (water : Prop) (received : Prop) (bound : Prop) : instructions charity water received → account «rabbi-yochanan-b-napacha» charity water bound → (bound ↔ charity ∧ ¬received) := by
  unfold instructions account at *
  grind

theorem receiptRuleChallenged (charity : Prop) (water : Prop) (received : Prop) (bound : Prop) : instructions charity water received → account «rabbi-yochanan-b-napacha» charity water bound → (¬(bound → received) ↔ ¬water) := by
  unfold instructions account at *
  grind

end Talmud.GivingToAnother
