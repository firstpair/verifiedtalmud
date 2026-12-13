import VerifiedTalmud.Catalog

namespace Talmud.JudicialPreference
open Catalog
set_option autoImplicit false

def gain (p : Person) (i h a b : Nat) := p=«rav-nachman-b-yaakov» ∧ (a+h=i+h ∧ b=0)

theorem scope (i h a b : Nat) (x : gain «rav-nachman-b-yaakov» i h a b) : (a=b ↔ i=0) ∧ i+h-a=h := by
  unfold gain at *
  grind

theorem change (i h a b k : Nat) (x : gain «rav-nachman-b-yaakov» i h a b) : gain «rav-nachman-b-yaakov» i (h+k) a b ∧ (gain «rav-nachman-b-yaakov» (i+k) h a b ↔ k=0) := by
  unfold gain at *
  grind

end Talmud.JudicialPreference
