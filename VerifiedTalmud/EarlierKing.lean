import VerifiedTalmud.Catalog

namespace Talmud.EarlierKing
open Catalog
set_option autoImplicit false

def order (p : Person) (q : Person) (j a t v : Nat) := p=«yerovam-(son-of-nebat)» ∧ q=«ahab» ∧ j<a ∧ t≤v

theorem criteria (j a t v : Nat) (x : order «yerovam-(son-of-nebat)» «ahab» j a t v) : ¬(j<a → v<t) ∧ 1≤a-j := by

  unfold order at *
  grind

theorem separate (j a t v : Nat) (x : order «yerovam-(son-of-nebat)» «ahab» j a t v) (h : t<v) : ¬(j<a ↔ v<t) ∧ ¬ order «yerovam-(son-of-nebat)» «ahab» a j v t := by

  unfold order at *
  grind

end Talmud.EarlierKing
