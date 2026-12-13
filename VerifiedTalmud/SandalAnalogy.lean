import VerifiedTalmud.Catalog

namespace Talmud.SandalAnalogy
open Catalog
set_option autoImplicit false

def explanation (p : Person) (sabbath court : Prop) :=
  p = «shmuel-(amora)» ∧ sabbath ∧ ¬court

theorem uniform (s : Prop) : ¬explanation «shmuel-(amora)» s s := by
  unfold explanation at *
  grind

theorem switch (s c : Prop) (h : explanation «shmuel-(amora)» s c) : s ≠ c ∧ ¬explanation «shmuel-(amora)» c s := by
  unfold explanation at *
  grind

end Talmud.SandalAnalogy
