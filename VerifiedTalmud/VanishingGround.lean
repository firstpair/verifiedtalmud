import VerifiedTalmud.Catalog

namespace Talmud.VanishingGround
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 9:3:1–2.
MODELING: Index the disappearance of the stated obstacle by the first instant it is absent. Assume it stays absent. Compare Samuel’s initial error with Ila’s report of a vow dependent on a condition, applied to this monotone case. -/

def released (p : Person) (start change now : Nat) :=
  (p = «shmuel-(amora)» ∧ change ≤ start) ∨
  (p = «rabbi-ila-jerusalem» ∧ change ≤ now)

theorem interval (s c n : Nat) :
    (released «rabbi-ila-jerusalem» s c n ∧ ¬released «shmuel-(amora)» s c n) ↔
    s < c ∧ c ≤ n := by
  have e : «shmuel-(amora)» ≠ «rabbi-ila-jerusalem» := by decide
  simp [released,e,Ne.symm e]
  omega

theorem noReverse (s c n : Nat) (h : s ≤ n)
    (a : released «shmuel-(amora)» s c n) : released «rabbi-ila-jerusalem» s c n := by
  have e : «shmuel-(amora)» ≠ «rabbi-ila-jerusalem» := by decide
  simp [released,e,Ne.symm e] at *
  omega

theorem persistentGap (s c n : Nat) (h : s < c) (h' : c ≤ n) (k : Nat) :
    released «rabbi-ila-jerusalem» s c (n+k) ∧ ¬released «shmuel-(amora)» s c (n+k) := by
  rw [interval]
  omega

end Talmud.VanishingGround
