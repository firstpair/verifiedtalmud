import VerifiedTalmud.Catalog

namespace Talmud.ConceptionSequence
open Catalog

/- SOURCE: Sanhedrin 80a:4–7.
MODELING: The reply to Rava restricts the earlier permitted case to conception after the incident and birth before judgment. Do not resolve the later mixed-cause question. -/

def conceptionSequence (p : Person) (incident : Nat) (conception : Nat) (birth : Nat) (judgment : Nat) := p=rava ∧ (incident<conception ∧ conception≤birth ∧ birth<judgment)

theorem criterion (incident : Nat) (conception : Nat) (birth : Nat) (judgment : Nat) (h : conceptionSequence rava incident conception birth judgment) : incident+2≤judgment := by
  unfold conceptionSequence at *
  grind

theorem consequence (incident : Nat) (conception : Nat) (birth : Nat) (judgment : Nat) (h : conceptionSequence rava incident conception birth judgment) (u : judgment=incident+2) : conception=incident+1 ∧ birth=conception := by
  unfold conceptionSequence at *
  grind

end Talmud.ConceptionSequence
