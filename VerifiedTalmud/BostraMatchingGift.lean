import VerifiedTalmud.Catalog

namespace Talmud.BostraMatchingGift
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 3:4:5.
MODELING: Model the matching pledge honored by Resh Lakish in Bostra. Assume the donor's pledge came in addition to the observed communal amount. Work in integral units. -/

def pledge (p : Person) (community : Nat) (donor : Nat) (combined : Nat) := p=«rabbi-shimon-b-lakish» ∧ donor=community ∧ combined=community+donor

theorem minimumForAnOddTarget (community : Nat) (donor : Nat) (combined : Nat) (target : Nat) : pledge «rabbi-shimon-b-lakish» community donor combined → (2*target+1≤combined ↔ target<community) := by
  unfold pledge at *
  grind

theorem effectOfAnExtraContribution (c : Nat) (d a e b : Nat) : pledge «rabbi-shimon-b-lakish» c d a → pledge «rabbi-shimon-b-lakish» (c+1) e b → e=d+1 ∧ b=a+2 := by
  unfold pledge at *
  grind

end Talmud.BostraMatchingGift
