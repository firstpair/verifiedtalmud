import VerifiedTalmud.Catalog

namespace Talmud.ForeignDoubt
open Catalog
set_option autoImplicit false

def barred (p : Person) (certain : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ certain

theorem identifies (c : Prop) :
    ¬(barred «rabbi-yochanan-b-napacha» c ↔ barred «rabbi-eliezer-b-hyrcanus» c) ↔ c := by
  simp [barred,show «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yochanan-b-napacha» by decide]

theorem weak_sample (sample : Nat → Prop) :
    (∀ i, barred «rabbi-yochanan-b-napacha» (sample i) ↔ barred «rabbi-eliezer-b-hyrcanus» (sample i)) ↔
     ¬∃ i, sample i := by
  simp [barred,show «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yochanan-b-napacha» by decide]

end Talmud.ForeignDoubt
