import VerifiedTalmud.Catalog

namespace Talmud.ProvisionalCost
open Catalog
set_option autoImplicit false

def outlay (p : Person) (m f u : Nat) := if p=«rabbi-tarfon» then m+f+u else u

theorem excess (m f u : Nat) : outlay «rabbi-tarfon» m f u - outlay «rabbi-akiva» m f u=m+f := by
  have h : «rabbi-akiva» ≠ «rabbi-tarfon» := by decide
  simp [outlay,h]

theorem threshold (m f u b : Nat) (x : u≤b) : b<outlay «rabbi-tarfon» m f u ∧ outlay «rabbi-akiva» m f u≤b ↔ b-u<m+f := by
  have h : «rabbi-akiva» ≠ «rabbi-tarfon» := by decide
  simp [outlay,h]
  omega

end Talmud.ProvisionalCost
