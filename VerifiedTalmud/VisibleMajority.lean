import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 48a:4. Rabbi Yirmeya accepts six grain diners out of ten. Rabbi Zeira requires a conspicuous majority and accepts seven.
MODEL: Assume the ten diners otherwise qualify and compare integral grain counts against the two thresholds.
-/
namespace Talmud.VisibleMajority
open Catalog

def test (v : Person) (grain : Nat) := grain≤10 ∧ (if v=«rav-zera» then 7 else 6)≤grain

theorem split (n : Nat) :
    (test «rabbi-yirmeyah» n ∧ ¬test «rav-zera» n) ↔ n=6 := by
  simp [test,«rav-zera»,«rabbi-yirmeyah»] at * <;> omega

theorem replacement (n : Nat) (h : n≤10) :
    test «rav-zera» n ↔ (∀ k, k≤1 → test «rabbi-yirmeyah» (n-k)) := by
  constructor
  · intro x k y; simp [test,«rav-zera»,«rabbi-yirmeyah»] at *; omega
  · intro f; have a:=f 1 (by decide); simp [test,«rav-zera»,«rabbi-yirmeyah»] at *; omega

end Talmud.VisibleMajority
