import VerifiedTalmud.Catalog

namespace Talmud.TwoNightRecitations
open Catalog

/- SOURCE: Berakhot 8b:18–21.
MODELING: Use strict order on a local timeline around dawn in the first report. The second reading can count as morning because some rise then even while it is dark. Assume this special occasion only. -/

def caseData (p : Person) (first : Nat) (dawn : Nat) (second : Nat) (rising : Prop) (dark : Prop) := p=«shimon-bar-yochai» ∧ first<dawn ∧ dawn<second ∧ rising ∧ dark

def eligible (dawn : Nat) (second : Nat) (rising : Prop) := dawn<second ∧ rising

theorem differentSenses (first : Nat) (dawn : Nat) (second : Nat) (rising : Prop) (dark : Prop) : caseData «shimon-bar-yochai» first dawn second rising dark → eligible dawn second rising ∧ dark ∧ ¬eligible dawn first rising := by
  unfold caseData eligible at *
  grind

theorem preservingThePair (first : Nat) (dawn : Nat) (second : Nat) (rising : Prop) (dark : Prop) : caseData «shimon-bar-yochai» first dawn second rising dark → ∀ d : Nat, caseData «shimon-bar-yochai» first dawn (second-d) rising dark ↔ d<second-dawn := by
  unfold caseData at *
  grind

end Talmud.TwoNightRecitations
