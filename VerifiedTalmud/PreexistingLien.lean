import VerifiedTalmud.Catalog

namespace Talmud.PreexistingLien
open Catalog

/- SOURCE: Ketubot 102b:1.
MODELING: Compare Yohanan's direct extension of Yishmael's position with Lakish's restriction to an antecedent Torah obligation. -/

def direct (p : Person) (applies : Prop) := p=«rabbi-yochanan-b-napacha» ∧ applies

def limited (p : Person) (lien : Prop) (applies : Prop) := p=«rabbi-shimon-b-lakish» ∧ (applies ↔ lien)

theorem diagnosticInstance (lien : Prop) (applies : Prop) : direct «rabbi-yochanan-b-napacha» applies ∧ ¬limited «rabbi-shimon-b-lakish» lien applies ↔ applies ∧ ¬lien := by
  unfold direct limited at *
  grind

theorem originalCaseCannotDecide (lien : Prop) : lien → limited «rabbi-shimon-b-lakish» lien True ∧ direct «rabbi-yochanan-b-napacha» True ∧ limited «rabbi-shimon-b-lakish» False False ∧ ¬direct «rabbi-yochanan-b-napacha» False := by
  unfold direct limited at *
  grind

end Talmud.PreexistingLien
