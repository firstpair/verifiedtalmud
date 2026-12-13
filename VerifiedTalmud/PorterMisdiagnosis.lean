import VerifiedTalmud.Catalog

namespace Talmud.PorterMisdiagnosis
open Catalog

/- SOURCE: Bava Metzia 80b:3.
MODELING: Contrast Abaye's immediate collapse with Ashi's explanation for continued carrying. Restrict the diagnosis to a delayed case and distinguish ability to notice an overload from its reality. -/

def instant (p : Person) (immediate : Prop) := p=abaye ∧ immediate

def mistake (p : Person) (overloaded : Prop) (blamesWeakness : Prop) (notices : Prop) := p=«rav-ashi» ∧ overloaded ∧ blamesWeakness ∧ ¬notices

theorem noticingAsHiddenPremise (overloaded : Prop) (blamesWeakness : Prop) (notices : Prop) : mistake «rav-ashi» overloaded blamesWeakness notices → ¬(overloaded → notices) := by
  unfold mistake at *
  grind

theorem roomForDelay (immediate : Prop) (overloaded : Prop) (blamesWeakness : Prop) (notices : Prop) : overloaded → ¬immediate → ((instant abaye immediate ∨ mistake «rav-ashi» overloaded blamesWeakness notices) ↔ blamesWeakness ∧ ¬notices) := by
  unfold instant mistake at *
  grind

end Talmud.PorterMisdiagnosis
