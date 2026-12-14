import VerifiedTalmud.Catalog

namespace Talmud.WalnutRipening
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 1:2:1.
MODELING: Compare the walnut tests without stipulating the botanical order of the two stages. -/

def ordinary (compartments : Nat) (now : Nat) := compartments≤now

def judah (p : Person) (shell : Nat) (now : Nat) := p=«rabbi-yehudah-b-ilai» ∧ shell≤now

theorem divergenceBothWays (compartments : Nat) (shell : Nat) (now : Nat) : ¬(ordinary compartments now ↔ judah «rabbi-yehudah-b-ilai» shell now) ↔ (compartments≤now ∧ now<shell) ∨ (shell≤now ∧ now<compartments) := by
  unfold ordinary judah at *
  grind

theorem agreementDeterminesTiming (compartments : Nat) (shell : Nat) : (∀ n : Nat, ordinary compartments n ↔ judah «rabbi-yehudah-b-ilai» shell n) → shell=compartments := by
  unfold ordinary judah
  intro h
  have a:=h shell
  have b:=h compartments
  grind

end Talmud.WalnutRipening
