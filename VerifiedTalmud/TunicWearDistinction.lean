import VerifiedTalmud.Catalog

namespace Talmud.TunicWearDistinction
open Catalog

/- SOURCE: Kiddushin 54a:1–3.
MODELING: Read Meir's worn-tunic statement according to the reply restricting it to worn garments. Compare an attempted extension to unworn ones without deciding unrelated sacred property cases. -/

def restricted (p : Person) (worn : Prop) (misuse : Prop) := p=«rabbi-meir» ∧ (worn → misuse)

def extension (worn : Prop) (misuse : Prop) := ¬worn → misuse

theorem gapInObjection (worn : Prop) (misuse : Prop) : restricted «rabbi-meir» worn misuse ∧ ¬extension worn misuse ↔ ¬worn ∧ ¬misuse := by
  unfold restricted extension at *
  grind

theorem bothReadings (worn : Prop) (misuse : Prop) : restricted «rabbi-meir» worn misuse ∧ extension worn misuse ↔ misuse := by
  unfold restricted extension at *
  grind

end Talmud.TunicWearDistinction
