import VerifiedTalmud.Catalog

namespace Talmud.ConfessionSignal
open Catalog
set_option autoImplicit false

/- Model the objectors' possibility that everyone uses the exception. -/
def formula (p : Person) (wronged imitates : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ (wronged ∨ imitates)

theorem separates (imitates : Prop) :
    (∀ w, formula «rabbi-yehudah-b-ilai» w imitates → w) ↔ ¬imitates := by
  unfold formula
  constructor
  · exact fun h i => h False ⟨rfl,.inr i⟩
  · grind

theorem indistinguishable :
    ¬∃ decode : Prop → Prop, ∀ w, (decode (formula «rabbi-yehudah-b-ilai» w True) ↔ w) := by
  rintro ⟨f,h⟩
  simp [formula] at h
  exact (h False).mp ((h True).mpr trivial)

end Talmud.ConfessionSignal
