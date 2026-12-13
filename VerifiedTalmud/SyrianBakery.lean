import VerifiedTalmud.Catalog

namespace Talmud.SyrianBakery
open Catalog
set_option autoImplicit false

def demay (p : Person) (s g c : Prop) := p=«rabban-gamliel» ∧ (g ∧ (c ↔ s))

theorem suspicion (s g c : Prop) (x : demay «rabban-gamliel» s g c) : (g ∧ ¬c ↔ ¬s) ∧ (c → g) := by
  unfold demay at *
  grind

theorem basis (s g c : Prop) (x : demay «rabban-gamliel» s g c) : demay «rabban-gamliel» (¬s) g (¬c) ∧ ¬demay «rabban-gamliel» (¬s) g c := by
  unfold demay at *
  grind

end Talmud.SyrianBakery
