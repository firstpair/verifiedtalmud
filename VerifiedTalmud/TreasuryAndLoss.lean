import VerifiedTalmud.Catalog

namespace Talmud.TreasuryAndLoss
open Catalog

/- SOURCE: Chullin 139a:11.
MODELING: In the stated money case compare Yohanan's responsibility until receipt with Lakish's treasury argument. Treat loss at receipt as no longer before delivery and ignore other grounds. -/

def john (p : Person) (designated : Nat) (loss : Nat) (delivery : Nat) (responsible : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (responsible ↔ designated≤loss ∧ loss<delivery)

def lakish (p : Person) (responsible : Prop) := p=«rabbi-shimon-b-lakish» ∧ ¬responsible

theorem disputedInterval (designated : Nat) (loss : Nat) (delivery : Nat) (responsible : Prop) : john «rabbi-yochanan-b-napacha» designated loss delivery responsible → (¬lakish «rabbi-shimon-b-lakish» responsible ↔ designated≤loss ∧ loss<delivery) := by
  unfold john lakish at *
  grind

theorem sametimeTransfer (designated : Nat) (loss : Nat) (delivery : Nat) (responsible : Prop) : designated=delivery → (john «rabbi-yochanan-b-napacha» designated loss delivery responsible ↔ lakish «rabbi-shimon-b-lakish» responsible) := by
  unfold john lakish at *
  grind

end Talmud.TreasuryAndLoss
