import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 1:3:1. Simeon requires the measure at the end. Judah allows adding to one standing stalk.
MODEL: Count a prescribed measure in stalks. Compare the two terminal conditions with enough extra produce available.
-/
namespace Talmud.LastStalk
open Catalog

def terminal (v : Person) (required left : Nat) :=
  if v=«shimon-bar-yochai» then required≤left else 1≤left

theorem gap (n r : Nat) :
    (terminal «rabbi-yehudah-b-ilai» n r ∧ ¬terminal «shimon-bar-yochai» n r) ↔
      1≤r ∧ r<n := by
  simp [terminal,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»]

theorem agreement (n : Nat) (h : 0<n) :
    (∀ r, terminal «rabbi-yehudah-b-ilai» n r ↔ terminal «shimon-bar-yochai» n r) ↔ n=1 := by
  simp [terminal,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»]
  constructor
  · intro a; specialize a 1; omega
  · intro a; subst n; simp

end Talmud.LastStalk
