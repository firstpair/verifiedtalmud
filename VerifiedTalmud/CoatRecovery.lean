import VerifiedTalmud.Catalog

namespace Talmud.CoatRecovery
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 7:2:6.
MODELING: Model access to the two respondents in the coat case. Do not add payments or resolve the pronoun in the later Levi example. -/

def elder (p : Person) (first : Prop) (second : Prop) := p=«rabbi-chiyya» ∧ first ∧ ¬second

def yannai (p : Person) (first : Prop) (second : Prop) := p=«rabbi-yannai» ∧ first ∧ second

theorem sharedConclusion (first : Prop) (second : Prop) : (elder «rabbi-chiyya» first second ∨ yannai «rabbi-yannai» first second) ↔ first := by
  unfold elder yannai at *
  grind

theorem decisiveFact (first : Prop) (second : Prop) : first → (yannai «rabbi-yannai» first second ∧ ¬elder «rabbi-chiyya» first second ↔ second) := by
  unfold elder yannai at *
  grind

end Talmud.CoatRecovery
