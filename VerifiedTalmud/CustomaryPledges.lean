import VerifiedTalmud.Catalog

namespace Talmud.CustomaryPledges
open Catalog

/- SOURCE: Arakhin 20a:28–30.
MODELING: Apply Meir's meaningful utterance principle and Shimon’s ordinary manner filter as jointly required for an effective pledge in the proposed reading. Whole and half differ in custom. -/

def interpret (p : Person) (meaningful : Prop) := p=«rabbi-meir» ∧ meaningful

def filterRule (p : Person) (meaningful : Prop) (usual : Prop) (bound : Prop) := p=«shimon-bar-yochai» ∧ (bound ↔ meaningful ∧ usual)

theorem customDeterminesResult (meaningful : Prop) (usual : Prop) (bound : Prop) : interpret «rabbi-meir» meaningful → filterRule «shimon-bar-yochai» meaningful usual bound → (bound ↔ usual) := by
  unfold interpret filterRule at *
  grind

theorem whyMeaningAloneFails (meaningful : Prop) : interpret «rabbi-meir» meaningful → ∀ a b : Prop, filterRule «shimon-bar-yochai» meaningful True a → filterRule «shimon-bar-yochai» meaningful False b → a ∧ ¬b := by
  unfold interpret filterRule at *
  grind

end Talmud.CustomaryPledges
