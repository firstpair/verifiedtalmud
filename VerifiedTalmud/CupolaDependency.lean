import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 10:1:15. Rabbi Elazar and Rabbi Samuel bar Nahman supply two analogies without assigning the cupola to either individually.
MODEL: For the cupola analogy alone use a count n of stones and k initially weakened. A single weakened stone affects the whole. Do not transfer the claim to real engineering.
-/
namespace Talmud.CupolaDependency
open Catalog

def test (v w : Person) (n k t : Nat) := v=«rabbi-elazar-b-pedat» ∧ w=«rabbi-shmuel-b-nahmani» ∧ (k≤n ∧ ((k=0 ∧ t=0) ∨ (0<k ∧ t=n)))

theorem criterion (n k t : Nat) (q : test «rabbi-elazar-b-pedat» «rabbi-shmuel-b-nahmani» n k t) :
    (k<t ↔ 0<k ∧ k<n) ∧ (0<t ↔ 0<k) := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-shmuel-b-nahmani»] at * <;> grind

theorem boundary (n k t j : Nat) (q : test «rabbi-elazar-b-pedat» «rabbi-shmuel-b-nahmani» n k t) (h : k≤j) (i : j≤n) :
    (test «rabbi-elazar-b-pedat» «rabbi-shmuel-b-nahmani» n j t ↔ k>0 ∨ j=0) := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-shmuel-b-nahmani»] at * <;> grind

end Talmud.CupolaDependency
