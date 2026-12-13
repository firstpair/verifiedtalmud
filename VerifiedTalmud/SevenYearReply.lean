import VerifiedTalmud.Catalog

namespace Talmud.SevenYearReply
open Catalog

/- SOURCE: Bekhorot 8b:4.
MODELING: Joshua’s reply in the narrative assumes seven years including an unobserved earlier interval. Treat this solely as arithmetic of the account, without making a zoological claim. -/

def sevenYearReply (p : Person) (prior : Nat) (observed : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (prior+observed=7)

theorem criterion (prior : Nat) (observed : Nat) (h : observed=3) : sevenYearReply «rabbi-yehoshua-b-hananyah» prior observed ↔ prior=4 := by
  unfold sevenYearReply at *
  grind

theorem consequence (prior : Nat) (observed : Nat) (n : Nat) (h : n≤observed) : sevenYearReply «rabbi-yehoshua-b-hananyah» (prior+n) (observed-n) ↔ sevenYearReply «rabbi-yehoshua-b-hananyah» prior observed := by
  unfold sevenYearReply at *
  grind

end Talmud.SevenYearReply
