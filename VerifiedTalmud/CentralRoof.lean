import VerifiedTalmud.Catalog

namespace Talmud.CentralRoof
open Catalog

/- SOURCE: Sukkah 18a:1–4.
MODELING: Read Rav Huna son of Rav Yehoshua’s mirrored roof as twelve equal strips spanning forty-eight handbreadths. Five strips lie between either side and the two meeting central strips. -/

def plan (p : Person) (strip side middle : Nat) :=
 p=«rav-huna-b-r-yehoshua» ∧ side=5*strip ∧ middle=2*strip ∧ 2*side+middle=48

theorem center (w s m : Nat) (h : plan «rav-huna-b-r-yehoshua» w s m) : m=8 ∧ s=20 ∧ w=4 := by
  unfold plan at *
  grind

theorem useful (n w s m : Nat) (h : plan «rav-huna-b-r-yehoshua» w s m) : w<n ∧ n≤m ↔ 5≤n ∧ n≤8 := by
  unfold plan at *
  grind

end Talmud.CentralRoof
