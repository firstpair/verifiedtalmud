import VerifiedTalmud.Catalog

namespace Talmud.WoodMoisture
open Catalog
set_option autoImplicit false

def oozes (p : Person) (pomegranate fresh intermediate : Prop) :=
  p = «rabbi-chiyya-b-abba» ∧ (fresh ∨ (intermediate ∧ ¬pomegranate))

theorem distinction (f m : Prop) : (oozes «rabbi-chiyya-b-abba» False f m ∧ ¬oozes «rabbi-chiyya-b-abba» True f m) ↔ m ∧ ¬f := by
  unfold oozes at *
  grind

theorem commonDry (f m : Prop) : (∀ p : Prop, ¬oozes «rabbi-chiyya-b-abba» p f m) ↔ ¬f ∧ ¬m := by
  constructor
  · intro h
    simpa [oozes] using h False
  · rintro ⟨a,b⟩ p
    simp [oozes,a,b]

end Talmud.WoodMoisture
