import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 7:2:2. Abbahu reports Yohanan’s two consequences. The answer distinguishes consequences assigned to one court from a separate religious obligation.
MODEL: Model the simultaneous case under a ban on duplicating one forum’s consequences.
-/
namespace Talmud.SeparateForums
open Catalog

def compatible (report : Person) (a b same : Prop) :=
  report=«rabbi-yochanan-b-napacha» ∧ ¬(a ∧ b ∧ same)

theorem forced (a b : Prop) :
    (compatible «rabbi-yochanan-b-napacha» a b False ∧
      ¬compatible «rabbi-yochanan-b-napacha» a b True) ↔ a ∧ b := by
  simp [compatible]

theorem necessary (s : Prop) :
    (∀ a b, compatible «rabbi-yochanan-b-napacha» a b s) ↔ ¬s := by
  constructor
  · intro h v; exact (h True True).2 ⟨trivial,trivial,v⟩
  · intro h a b; exact ⟨rfl,fun k => h k.2.2⟩

end Talmud.SeparateForums
