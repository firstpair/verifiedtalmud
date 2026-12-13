import VerifiedTalmud.Catalog

namespace Talmud.ArroganceImages
open Catalog
set_option autoImplicit false

def image (p : Person) (h a u : Prop) := (p=«rabbi-hama-b-r-hanina» ∧ (h → a)) ∨ (p=«ulla» ∧ (h → u))

theorem joint (h a u : Prop) (x : image «rabbi-hama-b-r-hanina» h a u) (y : image «ulla» h a u) (k : ¬a ∨ ¬u) : ¬h := by
  have distinct : «rabbi-hama-b-r-hanina» ≠ «ulla» := by decide
  unfold image at *
  grind

theorem independent (a u : Prop) : (image «rabbi-hama-b-r-hanina» True a u ∧ ¬ image «ulla» True a u) ↔ a ∧ ¬u := by
  have distinct : «rabbi-hama-b-r-hanina» ≠ «ulla» := by decide
  unfold image at *
  grind

end Talmud.ArroganceImages
