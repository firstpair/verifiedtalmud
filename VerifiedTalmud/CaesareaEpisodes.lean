import VerifiedTalmud.Catalog

namespace Talmud.CaesareaEpisodes
open Catalog
set_option autoImplicit false

def episodes (n : Nat) (i t a : Prop) := ((n=1 ∧ i ∧ ¬t ∧ ¬a) ∨ (n=2 ∧ ¬i ∧ t ∧ ¬a) ∨ (n=3 ∧ ¬i ∧ ¬t ∧ a))

theorem central (n : Nat) (i t a : Prop) (h : episodes n i t a) : (t ↔ ¬i ∧ ¬a) ∧ (i ∨ a ↔ n≠2) := by
  unfold episodes at *
  grind

theorem next (n : Nat) (i t a x y s : Prop) (h : episodes n i t a) (k : episodes (n+1) x y s) : ¬a ∧ ¬x ∧ (i ↔ y) ∧ (t ↔ s) := by
  unfold episodes at *
  grind

end Talmud.CaesareaEpisodes
