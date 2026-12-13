import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 71b:11-13. Samuel and Rabbi Yohanan differ over whether Rabbi Akiva’s separate row obligation extends to harvesting for storage.
MODEL: Assume n positive remaining rows and compare numbers of distinct peah allocations, one for all or one per row. Flag s indicates storage rather than roasting.
-/
namespace Talmud.HarvestRowsStorage
open Catalog

def test (v : Person) (s : Prop) (n c : Nat) := 0<n ∧ (v=«shmuel-(amora)» ∧ ((s ∧ c=1) ∨ (¬s ∧ c=n)) ∨ v=«rabbi-yochanan-b-napacha» ∧ c=n)

theorem criterion (s : Prop) (n c : Nat) (q : test «shmuel-(amora)» s n c) :
    ¬test «rabbi-yochanan-b-napacha» s n c ↔ s ∧ 1<n := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (n c d : Nat) (q : test «shmuel-(amora)» True n c) (p : test «rabbi-yochanan-b-napacha» True n d) :
    d-c=n-1 ∧ (d≥2*c ↔ 2≤n) := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.HarvestRowsStorage
