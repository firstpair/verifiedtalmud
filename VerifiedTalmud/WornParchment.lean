import VerifiedTalmud.Catalog

namespace Talmud.WornParchment
open Catalog
set_option autoImplicit false

def rank (p : Person) (tefillin mezuzah : Nat) :=
  if p = «shmuel-(amora)» then tefillin < mezuzah else mezuzah < tefillin

def reuseRule (t m : Nat) := t ≤ m ∧ ¬m ≤ t

theorem support (t m : Nat) :
    reuseRule t m ↔ rank «shmuel-(amora)» t m ∧ ¬rank «rav-huna» t m := by
  simp [rank,reuseRule,show «rav-huna» ≠ «shmuel-(amora)» by decide]
  omega

theorem one_direction (n : Nat) :
    ∃ t m, t ≤ m ∧ n ≤ t ∧ ¬rank «shmuel-(amora)» t m := by
  exact ⟨n,n,by simp [rank]⟩

end Talmud.WornParchment
