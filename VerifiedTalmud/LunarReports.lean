import VerifiedTalmud.Catalog

namespace Talmud.LunarReports
open Catalog
set_option autoImplicit false

/- Compare the two formulations for the sun question alone.
   Hold the other testimony fixed. -/
def passes (reader : Person) (position concavity : Prop) :=
  concavity ∧ (reader = «bar-kappara» → position)

theorem separates (a b : Prop) :
    passes «rabbi-yochanan-b-napacha» a b ∧ ¬passes «bar-kappara» a b ↔ b ∧ ¬a := by
  simp [passes,show «rabbi-yochanan-b-napacha» ≠ «bar-kappara» by decide]
  grind

theorem redundancy (valid : Prop → Prop → Prop) :
    (∀ a b, valid a b → (passes «rabbi-yochanan-b-napacha» a b ↔ passes «bar-kappara» a b)) ↔
      ∀ a b, valid a b → b → a := by
  simp [passes,show «rabbi-yochanan-b-napacha» ≠ «bar-kappara» by decide]

end Talmud.LunarReports
