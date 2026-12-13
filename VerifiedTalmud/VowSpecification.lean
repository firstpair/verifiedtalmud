import VerifiedTalmud.Catalog

namespace Talmud.VowSpecification
open Catalog

/- SOURCE: Menachot 103a:1–3.
MODELING: Rabbi Yohanan's timing condition concerns specification at the vow. Compare a rule counting specifications at either stage when the arrangement is later changed. -/

def first (p : Person) (vowed : Prop) (changed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ vowed ∧ changed

def eitherStage (vowed : Prop) (separated : Prop) (changed : Prop) := (vowed ∨ separated) ∧ changed

theorem laterSpecification (vowed : Prop) (separated : Prop) (changed : Prop) : ¬(first «rabbi-yochanan-b-napacha» vowed changed ↔ eitherStage vowed separated changed) ↔ ¬vowed ∧ separated ∧ changed := by
  unfold first eitherStage at *
  grind

theorem persistentTerms (vowed : Prop) (separated : Prop) (changed : Prop) : (separated → vowed) → (first «rabbi-yochanan-b-napacha» vowed changed ↔ eitherStage vowed separated changed) := by
  unfold first eitherStage at *
  grind

end Talmud.VowSpecification
