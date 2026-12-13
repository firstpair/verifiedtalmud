import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 44a:3. Rabbah bar bar Ḥana recalls a hundred companions collecting ten each or ten collecting a hundred each for Yoḥanan.
MODEL: Compare the two reported allocations of fruit as narrative quantities, without a dietary claim.
-/
namespace Talmud.GenosarGathering
open Catalog

def test (v : Person) (recipient : Person) (group share : Nat) := v=«rabbah-bar-bar-chanah» ∧ recipient=«rabbi-yochanan-b-napacha» ∧ (group=100 ∧ share=10 ∨ group=10 ∧ share=100)

theorem criterion (g s : Nat) (_h : test «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» g s) :
    g*s=1000 ∧ g+s=110 := by
  simp [test] at * <;> grind

theorem boundary (g s a b : Nat) (_h : test «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» g s) (_k : test «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» a b) :
    g<a ↔ b<s := by
  simp [test,«rabbah-bar-bar-chanah»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.GenosarGathering
