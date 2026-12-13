import VerifiedTalmud.Catalog

namespace Talmud.FirstbornHouse
open Catalog
set_option autoImplicit false

def substitute (p : Person) (o h : Prop) := p=«rabbi-akiva» ∧ (h → o)

theorem recipient (o h : Prop) (v : substitute «rabbi-akiva» o h) (x : ¬o) : ¬h ∧ ¬substitute «rabbi-akiva» o True := by
  unfold substitute at *
  grind

theorem distinguish (o h : Prop) (v : substitute «rabbi-akiva» o h) (x : ¬o) (l : Prop) (a : l) : ¬(l → h) ∧ ¬(l → o) := by
  unfold substitute at *
  grind

end Talmud.FirstbornHouse
