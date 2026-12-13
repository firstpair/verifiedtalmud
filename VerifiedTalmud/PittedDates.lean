import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 79b:1. Rabbi Yirmeya reconciles two pitted dates below an egg with one large date and pit above it.
MODEL: Use additive integer volumes, without assuming the two ordinary dates have the same flesh as the large one.
-/
namespace Talmud.PittedDates
open Catalog

def test (v : Person) (ordinary large pit egg : Nat) := v=«rabbi-yirmeyah» ∧ 2*ordinary<egg ∧ egg<large+pit

theorem feasible (o l p : Nat) :
    (∃ e, test «rabbi-yirmeyah» o l p e) ↔ 2*o+2≤l+p := by
  constructor
  · rintro ⟨e,h⟩; unfold test at h; omega
  · intro h; exact ⟨2*o+1,by simp [test]; omega⟩

theorem equalFlesh (o p e : Nat) (h : test «rabbi-yirmeyah» o o p e) :
    p≥o+2 ∧ 2*p>o+p := by
  simp [test] at * <;> omega

end Talmud.PittedDates
