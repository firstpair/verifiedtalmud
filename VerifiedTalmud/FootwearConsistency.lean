import VerifiedTalmud.Catalog

namespace Talmud.FootwearConsistency
open Catalog

/- SOURCE: Shabbat 66b:3–4.
MODELING: Test Rabbi Yohanan's correction of the entry report. Rule denotes accepting the inference from footwear qualifying for halitza to exclusion from the courtyard. -/

def consistency (p : Person) (validShoe : Prop) (entry : Prop) (rule : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (rule → validShoe → ¬entry)

theorem conflictingTraditions (validShoe : Prop) (entry : Prop) (rule : Prop) : consistency «rabbi-yochanan-b-napacha» validShoe entry rule → validShoe → entry → ¬rule := by
  unfold consistency at *
  grind

theorem recoveryByCorrection (validShoe : Prop) (entry : Prop) (rule : Prop) : validShoe → rule → (consistency «rabbi-yochanan-b-napacha» validShoe entry rule ↔ ¬entry) := by
  unfold consistency at *
  grind

end Talmud.FootwearConsistency
