import VerifiedTalmud.Catalog

namespace Talmud.GoodwillReading
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 1:8:13.
MODELING: Compare the two readings reported by Yohanan. Additional marks a further blemish in the already blemished case. Use the bracketed converse in Simeon's reading expressly. -/

def conditionalBar (p : Person) (accepted : Prop) (barred : Prop) := p=«shimon-bar-yochai» ∧ (barred ↔ accepted)

def sages (accepted : Prop) (additional : Prop) (barred : Prop) := (additional ∨ accepted) → barred

theorem contestedExtension (accepted : Prop) (additional : Prop) (barred : Prop) : conditionalBar «shimon-bar-yochai» accepted barred → (¬sages accepted additional barred ↔ additional ∧ ¬accepted) := by
  unfold conditionalBar sages at *
  grind

theorem roleOfTheConverse (accepted : Prop) (additional : Prop) (barred : Prop) : additional → ¬accepted → barred → sages accepted additional barred ∧ (accepted → barred) ∧ ¬conditionalBar «shimon-bar-yochai» accepted barred := by
  unfold conditionalBar sages at *
  grind

end Talmud.GoodwillReading
