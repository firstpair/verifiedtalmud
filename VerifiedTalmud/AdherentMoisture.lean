import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 79b:3-4. Rabbi Yehuda includes rewetting the flax with water even in quantity. Rav Pappa distinguishes adhering saliva.
MODEL: Represent original moisture and later water separately, assuming adhesion throughout. Compare with the first account restricted to original moisture.
-/
namespace Talmud.AdherentMoisture
open Catalog

def test (v : Person) (wet : Prop) (water : Nat) := wet ∨ (v=«rabbi-yehudah-b-ilai» ∧ 0<water)

theorem onset (w : Prop) (n : Nat) :
    (test «rabbi-yehudah-b-ilai» w n ∧ ¬w) ↔ ¬w ∧ 0<n := by
  simp [test] at * <;> grind

theorem dilution (w : Prop) (n : Nat) :
    (∃ more, ¬test «rabbi-yehudah-b-ilai» w (n+more)) ↔ ¬w ∧ n=0 := by
  constructor
  · rintro ⟨x,k⟩; simp [test] at k; grind
  · rintro ⟨a,h⟩; exact ⟨0,by simp [test,a,h]⟩

end Talmud.AdherentMoisture
