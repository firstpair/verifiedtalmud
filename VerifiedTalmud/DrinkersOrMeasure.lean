import VerifiedTalmud.Catalog

namespace Talmud.DrinkersOrMeasure
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:6:3.
MODELING: Use the text’s final diagnostic for the initially unattributed pair. Assume one reason per speaker, the other reason being volume. -/

def distribution (johnDrinkers : Prop) (eleazarDrinkers : Prop) := ¬(johnDrinkers ↔ eleazarDrinkers)

def diagnostic (p : Person) (johnDrinkers : Prop) (reversal : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (reversal → johnDrinkers)

theorem partnerIdentification (johnDrinkers : Prop) (eleazarDrinkers : Prop) (reversal : Prop) : distribution johnDrinkers eleazarDrinkers → diagnostic «rabbi-yochanan-b-napacha» johnDrinkers reversal → reversal → ¬eleazarDrinkers := by
  unfold distribution diagnostic at *
  grind

theorem residualAmbiguity (reversal : Prop) : ¬reversal → distribution True False ∧ diagnostic «rabbi-yochanan-b-napacha» True reversal ∧ distribution False True ∧ diagnostic «rabbi-yochanan-b-napacha» False reversal := by
  unfold distribution diagnostic at *
  grind

end Talmud.DrinkersOrMeasure
