import VerifiedTalmud.Catalog

namespace Talmud.DelayedShema
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 1:2:6.
MODELING: Yehuda reports his own recitation and intervening study before the other sages began. Use strict ordinal stages after the opening, without fixing astronomical times. -/

def account (p : Person) (opening : Nat) (first : Nat) (review : Nat) (later : Nat) := p=«rabbi-yehudah-b-ilai» ∧ opening≤first ∧ first<review ∧ review<later

theorem observableGap (opening : Nat) (first : Nat) (review : Nat) (later : Nat) : account «rabbi-yehudah-b-ilai» opening first review later → first+2≤later ∧ opening<later := by
  unfold account at *
  grind

theorem interveningAct (opening : Nat) (first : Nat) (review : Nat) (later : Nat) : account «rabbi-yehudah-b-ilai» opening first review later → later=first+2 → review=first+1 := by
  unfold account at *
  grind

end Talmud.DelayedShema
