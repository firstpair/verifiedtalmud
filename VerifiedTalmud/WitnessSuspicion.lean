import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 5b:3. Two discredited sets followed by a third. Compare 5b:4,6–7 on the distinction between claimant and witnesses.
MODEL: The only grounds considered are earlier failures with active solicitation and independent discrediting of the current set.
-/
namespace Talmud.WitnessSuspicion
open Catalog

def reject (v : Person) (history solicitation discredited : Prop) :=
  discredited ∨ (v = «rabbi-shimon-b-lakish» ∧ history ∧ solicitation)

theorem contested (h s d : Prop) :
    reject «rabbi-shimon-b-lakish» h s d ∧ ¬ reject «rabbi-elazar-b-pedat» h s d ↔
    h ∧ s ∧ ¬ d := by
  simp [reject, «rabbi-shimon-b-lakish», «rabbi-elazar-b-pedat»]
  grind

theorem independent (h s d : Prop) (k : reject «rabbi-yochanan-b-napacha» h s d) :
    ∀ h' s', reject «rabbi-shimon-b-lakish» h' s' d := by
  simp [reject, «rabbi-shimon-b-lakish», «rabbi-yochanan-b-napacha»] at *
  grind

end Talmud.WitnessSuspicion
