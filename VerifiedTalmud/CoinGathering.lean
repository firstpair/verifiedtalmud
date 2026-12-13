import VerifiedTalmud.Catalog

namespace Talmud.CoinGathering
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 5:1:4.
MODELING: Only the Temple tax formula ‘these’. Compare two transmissions under Eleazar’s name. Encode the two schools as sides rather than their founders. Exclude the separate formula ‘from these’ and the subsequent textual difficulty. -/

def donate (source : Person) (yose incremental shammai : Prop) :=
  source = «rabbi-elazar-b-pedat» ∧
    ((incremental ∧ shammai) ∨ (¬ incremental ∧ yose))

theorem reportGap (i s : Prop) :
    (donate «rabbi-elazar-b-pedat» True i s ∧
      ¬ donate «rabbi-elazar-b-pedat» False i s) ↔ ¬ i := by
  simp [donate]
  <;> grind

theorem schoolGap (y i : Prop) :
    (donate «rabbi-elazar-b-pedat» y i True ∧
      ¬ donate «rabbi-elazar-b-pedat» y i False) ↔ i := by
  simp [donate]
  <;> grind

theorem fixedLot (s : Prop) :
    donate «rabbi-elazar-b-pedat» True False s ∧
    ¬ donate «rabbi-elazar-b-pedat» False False s := by
  simp [donate]

end Talmud.CoinGathering
