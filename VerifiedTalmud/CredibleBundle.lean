import VerifiedTalmud.Catalog

namespace Talmud.CredibleBundle
open Catalog
set_option autoImplicit false

def credible (p : Person) (h r c : Prop) := p=«rabbi-zechariah-b-hakatzav» ∧ ((h → r) ∧ (c ↔ h ∧ ¬r))

theorem noSplit (h r c : Prop) (x : credible «rabbi-zechariah-b-hakatzav» h r c) : ¬c ∧ (¬r → ¬h) := by
  unfold credible at *
  grind

theorem alternatives (h c : Prop) : (credible «rabbi-zechariah-b-hakatzav» h h c ∧ credible «rabbi-zechariah-b-hakatzav» (¬h) (¬h) c) ↔ ¬c := by
  unfold credible at *
  grind

end Talmud.CredibleBundle
