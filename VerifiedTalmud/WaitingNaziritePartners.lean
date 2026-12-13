import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 8:1:5. Rabbi Yaakov the Southerner asks about impurity during the waiting interval for the two partners.
MODEL: Identify the interval prompting his question, not the legal consequence. The shorter term is thirty and the other either thirty or one hundred. Count completed days, assuming simultaneous starts.
-/
namespace Talmud.WaitingNaziritePartners
open Catalog

def test (v : Person) (n t : Nat) := v=«rebbi-jacob-the-southerner» ∧ ((n=30 ∨ n=100) ∧ 30≤t ∧ t<n)

theorem criterion (n t : Nat) (q : test «rebbi-jacob-the-southerner» n t) :
    n=100 ∧ 0<n-t ∧ n-t≤70 := by
  simp [test] at * <;> omega

theorem boundary (n t d : Nat) (q : test «rebbi-jacob-the-southerner» n t) :
    test «rebbi-jacob-the-southerner» n (t+d) ↔ d<n-t := by
  simp [test] at * <;> omega

end Talmud.WaitingNaziritePartners
