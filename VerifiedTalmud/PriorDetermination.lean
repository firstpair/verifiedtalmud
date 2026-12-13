import VerifiedTalmud.Catalog

namespace Talmud.PriorDetermination
open Catalog

/- SOURCE: Nazir 65b:4–5.
MODELING: Compare the Mishnah's state-dependent doubt outcome with the extension challenged after Rav's purity-first reading of the verse. -/

def mishna (established : Prop) (doubt : Prop) (impure : Prop) := doubt → (impure ↔ established)

def extension (p : Person) (doubt : Prop) (impure : Prop) := p=rav ∧ (doubt → ¬impure)

theorem limitOfExtension (established : Prop) (doubt : Prop) (impure : Prop) : ¬(mishna established doubt impure ↔ extension rav doubt impure) ↔ doubt ∧ established := by
  unfold mishna extension at *
  grind

theorem compatibleDoubt (established : Prop) (doubt : Prop) (impure : Prop) : mishna established doubt impure → extension rav doubt impure → doubt → ¬established ∧ ¬impure := by
  unfold mishna extension at *
  grind

end Talmud.PriorDetermination
