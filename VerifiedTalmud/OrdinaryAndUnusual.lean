import VerifiedTalmud.Catalog

namespace Talmud.OrdinaryAndUnusual
open Catalog

/- SOURCE: Sanhedrin 61a:7–10.
MODELING: Contrast the rejected extension to any degrading act with Eliezer's atypical offering case for Mercury. Model these categories alone. -/

def extension (typical : Prop) (degrading : Prop) := typical ∨ degrading

def narrow (p : Person) (typical : Prop) (offering : Prop) := p=Person.eliezer ∧ (typical ∨ offering)

theorem unusualOffering (typical : Prop) (degrading : Prop) (offering : Prop) : narrow Person.eliezer typical offering ∧ ¬extension typical degrading ↔ ¬typical ∧ offering ∧ ¬degrading := by
  unfold extension narrow at *
  grind

theorem degradationAlone (typical : Prop) (degrading : Prop) (offering : Prop) : extension typical degrading ∧ ¬narrow Person.eliezer typical offering ↔ degrading ∧ ¬typical ∧ ¬offering := by
  unfold extension narrow at *
  grind

end Talmud.OrdinaryAndUnusual
