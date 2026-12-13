import VerifiedTalmud.Catalog

namespace Talmud.MingledKav
open Catalog
set_option autoImplicit false

def survives (p : Person) (s c : Prop) := p=«rabbi-yehudah-b-ilai» ∧ s ∨ c

theorem wheat (c : Prop) : survives «rabbi-yehudah-b-ilai» True c ∧ (¬survives «rabbi-yehudah-b-ilai» False c ↔ ¬c) := by
  unfold survives at *
  grind

theorem independent (c : Prop) : (∀ t, survives «rabbi-yehudah-b-ilai» t c) ↔ c := by
  unfold survives at *
  constructor
  · intro h
    specialize h False
    grind
  · grind

end Talmud.MingledKav
