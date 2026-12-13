import VerifiedTalmud.Catalog

namespace Talmud.PatronBalance
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 4:2:1–2.
MODELING: Yannai’s reading of following the majority, restricted to civil decisions. Count votes on each side. The Mishnah’s printed witness wording is not a rule about proof by one witness here. -/

def prevails (p : Person) (credit : Nat) (debit : Nat) := p=«rabbi-yannai» ∧ (debit<credit)

theorem criterion (credit : Nat) (debit : Nat) (k : Nat) : prevails «rabbi-yannai» (credit+k) (debit+k) ↔ prevails «rabbi-yannai» credit debit := by
  unfold prevails at *
  grind

theorem consequence (credit : Nat) (debit : Nat) : ¬prevails «rabbi-yannai» credit debit ∧ prevails «rabbi-yannai» (credit+1) debit ↔ credit=debit := by
  unfold prevails at *
  grind

end Talmud.PatronBalance
