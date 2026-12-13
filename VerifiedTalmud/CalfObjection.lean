import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 24b:12. Rav Huna son of Rav Natan challenges Yohanan’s under-three answer from the report of calves.
MODEL: Use the passage’s chronological premise only, as a condition inside the argument. The anomalous parenthetical נ in §13 is read against repeated ג in §§10–13.
-/
namespace Talmud.CalfObjection
open Catalog

def proposed (v : Person) (age : Nat) :=
  v=«rabbi-yochanan-b-napacha» ∧ age<3

def objection (v : Person) (limit age : Nat) :=
  v=«rav-huna-b-rav-natan» ∧ limit≤age

theorem inconsistent (n : Nat) :
    ¬(proposed «rabbi-yochanan-b-napacha» n ∧ objection «rav-huna-b-rav-natan» 3 n) := by
  simp [proposed,objection] <;> omega

theorem sensitivity (limit : Nat) :
    (∃ age, proposed «rabbi-yochanan-b-napacha» age ∧
      objection «rav-huna-b-rav-natan» limit age) ↔ limit<3 := by
  simp [proposed,objection]
  constructor
  · rintro ⟨a,b,c⟩; omega
  · intro h; exact ⟨limit,h,Nat.le_refl _⟩

end Talmud.CalfObjection
