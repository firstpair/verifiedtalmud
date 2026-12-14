import VerifiedTalmud.Catalog

namespace Talmud.FirstThreeHours
open Catalog

/- SOURCE: Avodah Zarah 4b:10–11.
MODELING: Restrict Yosef’s caution to the first day mentioned, counting hours from one. Compare with a broader conjecture concerning all solitary prayers. -/

def caution (p : Person) (hour : Nat) (additional : Prop) (individual : Prop) := p=«rav-yosef-b-chiyya» ∧ 1≤hour ∧ hour≤3 ∧ additional ∧ individual

def broad (hour : Nat) (individual : Prop) := 1≤hour ∧ hour≤3 ∧ individual

theorem morningException (hour : Nat) (additional : Prop) (individual : Prop) : broad hour individual ∧ ¬caution «rav-yosef-b-chiyya» hour additional individual ↔ 1≤hour ∧ hour≤3 ∧ individual ∧ ¬additional := by
  unfold caution broad at *
  grind

theorem transition (hour : Nat) (additional : Prop) (individual : Prop) : caution «rav-yosef-b-chiyya» hour additional individual → (¬caution «rav-yosef-b-chiyya» (hour+1) additional individual ↔ hour=3) := by
  unfold caution at *
  grind

end Talmud.FirstThreeHours
