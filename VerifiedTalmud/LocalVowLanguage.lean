import VerifiedTalmud.Catalog

namespace Talmud.LocalVowLanguage
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 1:2:3.
MODELING: Test Jeremiah's ambiguity question against the response appealing to local speech. Compare exclusion by any profane use with exclusion by a local profane reading. Hold the local sacral use fixed by a separate variable. -/

def broad (p : Person) (localUse : Prop) (elsewhere : Prop) (profane : Prop) := p=«rabbi-yirmeyah» ∧ localUse ∧ ¬elsewhere ∧ ¬profane

def narrow (localUse : Prop) (profane : Prop) := localUse ∧ ¬profane

theorem geographicalScope (localUse : Prop) (elsewhere : Prop) (profane : Prop) : narrow localUse profane ∧ ¬broad «rabbi-yirmeyah» localUse elsewhere profane ↔ localUse ∧ ¬profane ∧ elsewhere := by
  unfold broad narrow at *
  grind

theorem whyTheExamplesMatter (localUse : Prop) (elsewhere : Prop) (profane : Prop) : localUse → profane → ¬broad «rabbi-yirmeyah» localUse elsewhere profane ∧ ¬narrow localUse profane := by
  unfold broad narrow at *
  grind

end Talmud.LocalVowLanguage
