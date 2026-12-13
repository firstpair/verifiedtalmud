import VerifiedTalmud.Catalog

namespace Talmud.DocumentPledge
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 10:1:6.
MODELING: Compare Meir’s document trigger and the monetary trigger in the intervening days, without settling either reading of Rachel’s precedence. -/

def meir (p : Person) (document : Nat) (day : Nat) := p=«rabbi-meir» ∧ document≤day

def rabbis (money : Nat) (day : Nat) := money≤day

theorem interveningInterval (document : Nat) (money : Nat) (day : Nat) : document≤money → (¬(meir «rabbi-meir» document day ↔ rabbis money day) ↔ document≤day ∧ day<money) := by
  unfold meir rabbis at *
  grind

theorem firstCommonDay (document : Nat) (money : Nat) (day : Nat) : document≤day → ¬rabbis money day → (meir «rabbi-meir» document (day+1) ∧ rabbis money (day+1) ↔ day+1=money) := by
  unfold meir rabbis at *
  grind

end Talmud.DocumentPledge
