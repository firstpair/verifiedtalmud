import VerifiedTalmud.Catalog

namespace Talmud.RepeatedDate
open Catalog

/- SOURCE: Gittin 87a:4–5.
MODELING: Yohanan’s answer uses repeated entries of the same calendar date. Count two distinct writing entries and a shared signing date, without requiring simultaneous acts. -/

def repeatedDate (p : Person) (a : Nat) (b : Nat) (signing : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (a=signing ∧ b=signing)

theorem criterion (a : Nat) (b : Nat) (signing : Nat) (h : repeatedDate «rabbi-yochanan-b-napacha» a b signing) : a=b := by
  unfold repeatedDate at *
  grind

theorem consequence (a : Nat) (b : Nat) : repeatedDate «rabbi-yochanan-b-napacha» a b a ↔ a=b := by
  unfold repeatedDate at *
  grind

end Talmud.RepeatedDate
