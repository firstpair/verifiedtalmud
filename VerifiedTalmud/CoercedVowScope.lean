import VerifiedTalmud.Catalog

namespace Talmud.CoercedVowScope
open Catalog

/- SOURCE: Nedarim 28a:1–2.
MODELING: Compare only the three disputed permissions under coercion. School names do not identify individual speakers. -/

def narrow (coerced : Prop) (oath : Prop) (initiates : Prop) (extra : Prop) := coerced ∧ ¬oath ∧ ¬initiates ∧ ¬extra

def wide (coerced : Prop) := coerced

theorem differenceInScope (coerced : Prop) (oath : Prop) (initiates : Prop) (extra : Prop) : ¬(narrow coerced oath initiates extra ↔ wide coerced) ↔ coerced ∧ (oath ∨ initiates ∨ extra) := by
  unfold narrow wide at *
  grind

theorem promptedVows (coerced : Prop) (oath : Prop) (initiates : Prop) (extra : Prop) : coerced → ¬initiates → ¬oath → ((narrow coerced oath initiates extra ↔ wide coerced) ↔ ¬extra) := by
  unfold narrow wide at *
  grind

end Talmud.CoercedVowScope
