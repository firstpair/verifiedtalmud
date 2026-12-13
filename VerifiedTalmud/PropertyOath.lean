import VerifiedTalmud.Catalog

namespace Talmud.PropertyOath
open Catalog
set_option autoImplicit false

def oath (p : Person) (i u l : Prop) := p=«rabbi-abba» ∧ ((u ↔ i) ∧ ¬l)

theorem contrast (i u l : Prop) (x : oath «rabbi-abba» i u l) : (¬(u ↔ l) ↔ i) ∧ (u → ¬l) := by
  unfold oath at *
  grind

theorem switch (i u l : Prop) (x : oath «rabbi-abba» i u l) : oath «rabbi-abba» (¬i) (¬u) l ∧ ¬oath «rabbi-abba» (¬i) u l := by
  unfold oath at *
  grind

end Talmud.PropertyOath
