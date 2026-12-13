import VerifiedTalmud.Catalog

namespace Talmud.BathhouseMethods
open Catalog

/- SOURCE: Berakhot 22a:23.
MODELING: Zeira distinguishes quantity and mode. Flags denote availability of each independently sufficient quantity, with pouring opposite immersion. -/

def route (p : Person) (nine : Prop) (forty : Prop) (pour : Prop) := p=«rav-zera» ∧ ((nine ∧ pour) ∨ (forty ∧ ¬pour))

theorem sittingInWater (nine : Prop) (forty : Prop) (pour : Prop) : nine → ¬forty → (route «rav-zera» nine forty pour ↔ pour) := by
  unfold route at *
  grind

theorem modeMatters (nine : Prop) (forty : Prop) (pour : Prop) : (route «rav-zera» nine forty pour ↔ route «rav-zera» nine forty (¬pour)) ↔ (nine ↔ forty) := by
  unfold route at *
  grind

end Talmud.BathhouseMethods
