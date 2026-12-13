import VerifiedTalmud.Catalog

namespace Talmud.CanalPartitions
open Catalog
set_option autoImplicit false

/- Model a linear field, no bypasses. Count canal cuts and steep
   but still cultivable hill boundaries separately. -/
def blocks (p : Person) (canals hills : Nat) :=
  if p = «rabbi-yehudah-b-ilai» then canals+1 else canals+hills+1

theorem reconstruction (c h total : Nat) (n : c+h=total) :
    blocks «rabbi-yehudah-b-ilai» c h + h = total+1 := by
  simp [blocks]
  omega

theorem cannot_count_all (n : Nat) (hn : 0<n) :
    ∃ c h d k, c+h=n ∧ d+k=n ∧ blocks «rabbi-yehudah-b-ilai» c h ≠ blocks «rabbi-yehudah-b-ilai» d k := by
  exact ⟨n,0,0,n,by simp [blocks]; omega⟩

end Talmud.CanalPartitions
