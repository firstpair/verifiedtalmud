import VerifiedTalmud.Catalog

namespace Talmud.PartialTransfer
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 7:9:3.
MODELING: For a positive quantity compare the sages’ partial-entry test with Yose the Galilean’s all-entry test. Measure this one ground only. -/

def someEntered (inside : Nat) := 0<inside

def allEntered (p : Person) (inside : Nat) (outside : Nat) := p=«rabbi-yose-hagelili» ∧ 0<inside ∧ outside=0

theorem mixedLocation (inside : Nat) (outside : Nat) : someEntered inside ∧ ¬allEntered «rabbi-yose-hagelili» inside outside ↔ 0<inside ∧ 0<outside := by
  unfold someEntered allEntered at *
  grind

theorem closingTheGap (inside : Nat) (outside : Nat) : 0<inside+outside → someEntered (inside+outside) ∧ allEntered «rabbi-yose-hagelili» (inside+outside) 0 := by
  unfold someEntered allEntered at *
  grind

end Talmud.PartialTransfer
