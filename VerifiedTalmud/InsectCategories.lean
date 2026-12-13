import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 106b:9. Rabbi Meir counts trapping the four named kinds and the Rabbis restrict liability to species ordinarily trapped.
MODEL: Count the four kinds by customary trapping, one hypothetical act per kind. Ordinary conditions only, excluding the subsequent locust exceptions.
-/
namespace Talmud.InsectCategories
open Catalog

def test (v : Person) (usual unusual : Nat) := v=«rabbi-meir» ∧ usual+unusual=4

theorem doubleCount (u n : Nat) (h : test «rabbi-meir» u n) :
    u+n=2*u ↔ u=2 ∧ n=2 := by
  simp [test] at * <;> omega

theorem witness (u n : Nat) (h : test «rabbi-meir» u n) :
    (∀ k, k<u+n → k<u) ↔ n=0 := by
  constructor
  · intro a; have b:=a 3; unfold test at h; omega
  · intro a; omega

end Talmud.InsectCategories
