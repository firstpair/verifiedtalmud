import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 60b:7-8. Rabbi Yohanan is aligned with Rabbi Nehorai’s five and seven examples.
MODEL: Assume an inclusive monotone threshold in whole units solely to test what these examples determine. No assignment of the unresolved six case from other passages.
-/
namespace Talmud.SandalBoundaryEvidence
open Catalog

def test (v w : Person) (k : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-nehorai» ∧ (5≤k ∧ ¬7≤k)

theorem criterion (k : Nat) (h : test «rabbi-yochanan-b-napacha» «rabbi-nehorai» k) :
    k=5 ∨ k=6 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-nehorai»] at * <;> omega

theorem boundary (k i n : Nat) (h : test «rabbi-yochanan-b-napacha» «rabbi-nehorai» k) (q : test «rabbi-yochanan-b-napacha» «rabbi-nehorai» i) (d : k<i) :
    k=5 ∧ i=6 ∧ ((k<n ∧ n≤i) ↔ n=6) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-nehorai»] at * <;> omega

end Talmud.SandalBoundaryEvidence
