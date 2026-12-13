import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 9:9:2. Yoḥanan attributes the exemption in the uncertain-order case to Nathan.
MODEL: Isolate otherwise valid pouring without eating. The inference treats exemption from a second offering as evidence of fulfilment.
-/
namespace Talmud.EatingAndFulfilment
open Catalog

def fits (reader view : Person) (eats fulfilled requiresEating : Prop) :=
  reader=«rabbi-yochanan-b-napacha» ∧ view=«rabbi-natan-habavli» ∧
  (requiresEating → fulfilled → eats)

theorem inference (e f : Prop) :
    (∀ r, fits «rabbi-yochanan-b-napacha» «rabbi-natan-habavli» e f r → ¬r) ↔ f ∧ ¬e := by
  constructor
  · intro h; have n : ¬(f → e) := fun k => h True ⟨rfl,rfl,fun _ => k⟩ trivial; grind
  · intro h r x y; exact h.2 (x.2.2 y h.1)

theorem underdetermined (e : Prop) :
    fits «rabbi-yochanan-b-napacha» «rabbi-natan-habavli» e False True ∧ fits «rabbi-yochanan-b-napacha» «rabbi-natan-habavli» e False False := by
  simp [fits]

end Talmud.EatingAndFulfilment
