import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 4b:8-12. Rabbi Yoḥanan places the evening Shema before prayer. Rabbi Yehoshua ben Levi emphasizes proximity to bed.
MODEL: Represent proximity by a final slot and require prayer before sleep. Assume whole distinct slots.
-/
namespace Talmud.BedtimeOrder
open Catalog

def test (v : Person) (reading prayer bed : Nat) := prayer<bed ∧ (if v=«rabbi-yochanan-b-napacha» then reading<prayer else reading+1=bed)

theorem incompatible (r p b : Nat) (h : test «rabbi-yochanan-b-napacha» r p b) :
    r+2≤b ∧ ¬test «rabbi-yehoshua-b-levi» r p b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehoshua-b-levi»] at * <;> omega

theorem feasible (r b : Nat) :
    (∃ p, test «rabbi-yochanan-b-napacha» r p b) ↔ r+2≤b := by
  constructor
  · rintro ⟨p,h⟩; exact (incompatible _ _ _ h).1
  · intro k; exact ⟨r+1,by simp [test]; omega⟩

end Talmud.BedtimeOrder
