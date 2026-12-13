import VerifiedTalmud.Catalog

namespace Talmud.AkavyaCourtyardReading
open Catalog

/- SOURCE: Pesachim 64b:7.
MODELING: Rival denotes a person equal to Akavya in both praised qualities. Compare Abaye's and Rava's readings of the courtyard clause without deriving discipline from personal merit. -/

def comparison (p : Person) (rival : Prop) := p=«akavyah-b-mahalalel» ∧ ¬rival

def automatic (p : Person) (rival : Prop) (agents : Prop) := p=abaye ∧ ¬agents ∧ ¬rival

def human (p : Person) (rival : Prop) (agents : Prop) := p=rava ∧ agents ∧ ¬rival

theorem invariantPraise (rival : Prop) (agents : Prop) : (automatic abaye rival agents ∨ human rava rival agents) ↔ comparison «akavyah-b-mahalalel» rival := by
  unfold comparison automatic human at *
  grind

theorem exclusiveInterpretations (rival : Prop) (agents : Prop) : comparison «akavyah-b-mahalalel» rival → (automatic abaye rival agents ↔ ¬human rava rival agents) := by
  unfold comparison automatic human at *
  grind

end Talmud.AkavyaCourtyardReading
