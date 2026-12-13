import VerifiedTalmud.Catalog

namespace Talmud.CivilSpread
open Catalog
set_option autoImplicit false

def liable (p : Person) (d : Nat) :=
  (p = «rabbi-eliezer-b-hyrcanus» ∧ d ≤ 16) ∨ (p = «rabbi-akiva» ∧ d ≤ 50)

theorem difference (d : Nat) :
    (liable «rabbi-akiva» d ∧ ¬liable «rabbi-eliezer-b-hyrcanus» d) ↔
    17 ≤ d ∧ d ≤ 50 := by
  have h : «rabbi-akiva» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  simp [liable,h,Ne.symm h]
  omega

theorem extension (d k : Nat) (h : liable «rabbi-eliezer-b-hyrcanus» d) (hk : k ≤ 34) :
    liable «rabbi-akiva» (d+k) := by
  have hn : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  simp [liable,hn] at h
  exact Or.inr ⟨rfl,by omega⟩

end Talmud.CivilSpread
