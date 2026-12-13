import VerifiedTalmud.Catalog

namespace Talmud.JudahStrip
open Catalog

/- SOURCE: Zevachim 53b:7–9.
MODELING: The tribal names refer to biblical territorial labels. Model Eleazar’s necessary condition on a base at the corner. Its location on Judah’s strip is incompatible with ownership by Benjamin even though the strip enters Benjamin’s surrounding region. -/

def fits (speaker owner : Person) (base : Prop) :=
  speaker=«rabbi-elazar-b-pedat» ∧ (base → owner=«benjamin»)

theorem excluded (b : Prop) (h : fits «rabbi-elazar-b-pedat» «judah» b) : ¬b := by
  have n : «judah» ≠ «benjamin» := by decide
  unfold fits at h
  grind

theorem defeatsFour (a b c d : Prop)
    (h : fits «rabbi-elazar-b-pedat» «judah» d) :
    ¬(a ∧ b ∧ c ∧ d) := by
  have e := excluded d h
  grind

theorem necessaryOnly :
    fits «rabbi-elazar-b-pedat» «benjamin» True ∧
    fits «rabbi-elazar-b-pedat» «benjamin» False := by
  simp [fits]

end Talmud.JudahStrip
