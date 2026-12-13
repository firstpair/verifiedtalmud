import VerifiedTalmud.Catalog

namespace Talmud.NarratedCounts
open Catalog
set_option autoImplicit false

def counts (t n r : Nat) := (t=300 ∧ n=100 ∧ r=150)

theorem comparison (t n r : Nat) (x : counts t n r) : t=r+r ∧ t=n+n+n := by
  unfold counts at *
  grind

theorem units (t n r : Nat) (x : counts t n r) : n<r ∧ r<n+n ∧ r-n=t-r-n := by
  unfold counts at *
  grind

def objection (p : Person) (b c a : Prop) := p=«rav-aha-b-rava» ∧ ((b → ¬c) ∧ (a → b))

theorem audience (b c a : Prop) (x : objection «rav-aha-b-rava» b c a) (y : c) : ¬a ∧ ¬b := by
  unfold objection at *
  grind

theorem converse : objection «rav-aha-b-rava» False False False ∧ objection «rav-aha-b-rava» True False True := by
  unfold objection at *
  grind

end Talmud.NarratedCounts
