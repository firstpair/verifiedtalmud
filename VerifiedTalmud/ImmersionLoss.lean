import VerifiedTalmud.Catalog

namespace Talmud.ImmersionLoss
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 2:2:3.
MODELING: Read the deputy’s lost immersion as a Ninth of Av exception for priests, following the Temple reference. Levi adopts that teaching. Consider only obligated persons and the two fasts named. Count foregone occasions rather than declaring a practical ruling. -/

def forego (p : Person) (priest av : Prop) :=
  (p=«rabbi-hanina-segan-hakohanim» ∨ p=«rabbi-levi») ∧ priest ∧ av

theorem common (c a : Prop) :
    (forego «rabbi-hanina-segan-hakohanim» c a ∨ forego «rabbi-levi» c a) ↔ c ∧ a := by
  simp [forego]

theorem distinguishes (c : Prop) :
    (forego «rabbi-levi» c True ↔ forego «rabbi-levi» c False) ↔ ¬c := by
  simp [forego]

theorem noFastOnly :
    ¬∃ f : Prop → Prop, ∀ c a, f a ↔ forego «rabbi-hanina-segan-hakohanim» c a := by
  rintro ⟨f,h⟩
  have a := h True True
  have b := h False True
  simp [forego] at a b
  contradiction

end Talmud.ImmersionLoss
