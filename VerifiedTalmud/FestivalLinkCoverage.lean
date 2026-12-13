import VerifiedTalmud.Catalog

namespace Talmud.FestivalLinkCoverage
open Catalog

/- SOURCE: Shevuot 10a:11–13.
MODELING: Compare the conjunction proof with Jonah's festival grouping in the cases under discussion. Festival denotes already accepted members and moon the additional class recognized via Abaye's precedent. -/

def initial (conjunct : Prop) := conjunct

def group (p : Person) (festival : Prop) := p=«rabbi-yonah» ∧ festival

def augmented (p : Person) (festival : Prop) (moon : Prop) := p=abaye ∧ (festival ∨ moon)

theorem uncoveredWording (conjunct : Prop) (festival : Prop) (moon : Prop) : ¬initial conjunct → (augmented abaye festival moon ↔ festival ∨ moon) := by
  unfold initial augmented at *
  grind

theorem roleOfPrecedent (festival : Prop) (moon : Prop) : augmented abaye festival moon ∧ ¬group «rabbi-yonah» festival ↔ moon ∧ ¬festival := by
  unfold group augmented at *
  grind

end Talmud.FestivalLinkCoverage
