import VerifiedTalmud.Catalog

namespace Talmud.SpeciesPrecedence
open Catalog
set_option autoImplicit false

def equalStanding (p : Person) (lamb goat : Nat) :=
  p = «rav-ashi» ∧ lamb = goat

theorem no_strict_rank (l g : Nat) (h : equalStanding «rav-ashi» l g) :
    ¬(l > g ∨ g > l) := by
  have := h.2
  omega

theorem reversal (l g : Nat) (usual : l ≥ g) (exceptional : g ≥ l) :
    equalStanding «rav-ashi» l g := by
  exact ⟨rfl,by omega⟩

theorem frequency_fails (k : Nat) :
    ∃ a b l g, a > k*b ∧ b > 0 ∧ equalStanding «rav-ashi» l g ∧ ¬l > g := by
  exact ⟨k+1,1,1,1,by simp,by decide,⟨rfl,rfl⟩,by decide⟩

end Talmud.SpeciesPrecedence
