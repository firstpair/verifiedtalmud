import VerifiedTalmud.Catalog

namespace Talmud.UntracedPriest
open Catalog
set_option autoImplicit false

def lineage (p : Person) (n : Nat) (k s : Prop) := p=«shmuel-(amora)» ∧ (0<n ∧ (k ↔ 1=n) ∧ (s → k))

theorem ten (k s : Prop) (x : lineage «shmuel-(amora)» 10 k s) : ¬k ∧ ¬s := by
  unfold lineage at *
  grind

theorem narrow (n : Nat) (k s : Prop) (x : lineage «shmuel-(amora)» n k s) (h : s) : n=1 ∧ ¬lineage «shmuel-(amora)» (n+1) k s := by
  unfold lineage at *
  grind

end Talmud.UntracedPriest
