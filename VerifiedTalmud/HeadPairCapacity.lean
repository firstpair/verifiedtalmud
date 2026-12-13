import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 10:1:5. Rabbi Yirmeya reports the estimate of room for two in the head-tefillin discussion.
MODEL: Treat two as the available capacity per person. Count complete units and independent places. This is a packing calculation without a ruling on weekday practice.
-/
namespace Talmud.HeadPairCapacity
open Catalog

def test (v : Person) (n p : Nat) := v=«rabbi-yirmeyah» ∧ (n≤2*p)

theorem criterion (n p : Nat) :
    test «rabbi-yirmeyah» n p ↔ (n+1)/2≤p := by
  simp [test] at * <;> omega

theorem boundary (n m p : Nat) (q : test «rabbi-yirmeyah» n p) (h : test «rabbi-yirmeyah» m p) :
    test «rabbi-yirmeyah» (n+m) (2*p-1) ↔ p=0 ∨ (2*p-n)+(2*p-m)≥2 := by
  simp [test] at * <;> omega

end Talmud.HeadPairCapacity
