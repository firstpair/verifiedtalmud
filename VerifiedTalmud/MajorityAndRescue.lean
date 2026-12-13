import VerifiedTalmud.Catalog

namespace Talmud.MajorityAndRescue
open Catalog

/- SOURCE: Ketubot 15b:5–6.
MODELING: Separate Rav's classification for maintenance from Shmuel's exception to majority reasoning for rescue. Possible means the possibility contemplated by the text. No inference about lineage. -/

def maintenance (p : Person) (members : Nat) (others : Nat) := p=rav ∧ others≤members

def rescue (p : Person) (members : Nat) (others : Nat) (possible : Prop) := p=«shmuel-(amora)» ∧ (possible ∨ others≤members)

theorem beyondTheMajority (members : Nat) (others : Nat) (possible : Prop) : rescue «shmuel-(amora)» members others possible ∧ ¬maintenance rav members others ↔ members<others ∧ possible := by
  unfold maintenance rescue at *
  grind

theorem lastTie (members : Nat) (others : Nat) (possible : Prop) : members=others → maintenance rav members others ∧ rescue «shmuel-(amora)» members others possible ∧ (rescue «shmuel-(amora)» members (others+1) possible ↔ possible) := by
  unfold maintenance rescue at *
  grind

end Talmud.MajorityAndRescue
