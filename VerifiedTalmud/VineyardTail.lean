import VerifiedTalmud.Catalog
/-! Jerusalem Kilayim 4:4:1,3–4. Count occupied and missing
positions in the configurations considered by Rabbi Yonah. A projected
position is not an actual vine. Do not resolve his legal question. -/
namespace Talmud.VineyardTail
open Catalog

def fills (reporter : Person) (rows width existing projected : Nat) :=
  reporter = «rabbi-yonah» ∧ existing + projected = rows * width
theorem small (p : Nat) : fills «rabbi-yonah» 2 3 5 p ↔ p = 1 := by
  simp [fills]
  omega
theorem doubled (a b : Nat) (h : fills «rabbi-yonah» 2 3 5 a) (k : fills «rabbi-yonah» 2 3 5 b) :
    a+b = 2 := by
  rw [small] at h k
  omega
theorem large (p : Nat) : fills «rabbi-yonah» 3 3 7 p ↔ p = 2 := by
  simp [fills]
  omega
theorem transfer (a b p : Nat) (h : fills «rabbi-yonah» 2 3 5 a) (k : fills «rabbi-yonah» 2 3 5 b) :
    fills «rabbi-yonah» 3 3 7 p ↔ p = a+b := by rw [large,doubled _ _ h k]
theorem insufficient (p : Nat) (h : fills «rabbi-yonah» 2 3 5 p) : ¬fills «rabbi-yonah» 3 3 7 p := by
  rw [small] at h
  rw [large]
  omega

end Talmud.VineyardTail
