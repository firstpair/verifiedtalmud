import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 111a:3. Resh Lakish takes a third of Shem’s descendants while Yoḥanan takes a third of Noah’s.
MODEL: Compare exact thirds of nested populations. No assumption of equal family sizes or historical estimate.
-/
namespace Talmud.ThirdsReferencePopulation
open Catalog

def test (v : Person) (shemGroup noahGroup remaining : Nat) := shemGroup≤noahGroup ∧ (v=«rabbi-shimon-b-lakish» ∧ 3*remaining=shemGroup ∨ v=«rabbi-yochanan-b-napacha» ∧ 3*remaining=noahGroup)

theorem criterion (s n a b : Nat) (_h : test «rabbi-shimon-b-lakish» s n a) (_k : test «rabbi-yochanan-b-napacha» s n b) :
    a≤b ∧ 3*(b-a)=n-s := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s n a b : Nat) (_h : test «rabbi-shimon-b-lakish» s n a) (_k : test «rabbi-yochanan-b-napacha» s n b) :
    a<b ↔ s<n := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.ThirdsReferencePopulation
