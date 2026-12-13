import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 1:3:6. Rabbi Ḥiyya and Rabbi Shimon son of Rabbi dispute parallel versus successive processions, yielding one or two offerings per location.
MODEL: Do not assign the views. Count offering-location pairs over the same n places under either attribution.
-/
namespace Talmud.ProcessionCoverage
open Catalog

def test (v : Person) (c : Prop) (n x : Nat) := (v=«rabbi-chiyya» ∧ ((c ∧ x=n) ∨ (¬c ∧ x=2*n))) ∨ (v=«rabbi-shimon-b-rabbi» ∧ ((¬c ∧ x=n) ∨ (c ∧ x=2*n)))

theorem criterion (c : Prop) (n x y : Nat) (h : test «rabbi-chiyya» c n x) (k : test «rabbi-shimon-b-rabbi» c n y) :
    x+y=3*n ∧ (x=y ↔ n=0) := by
  simp [test,«rabbi-chiyya»,«rabbi-shimon-b-rabbi»] at * <;> grind

theorem boundary (c : Prop) (n x y : Nat) (h : test «rabbi-chiyya» c n x) (k : test «rabbi-shimon-b-rabbi» c n y) (q : n>0) :
    x<y ↔ c := by
  simp [test,«rabbi-chiyya»,«rabbi-shimon-b-rabbi»] at * <;> grind

end Talmud.ProcessionCoverage
