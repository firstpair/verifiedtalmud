import VerifiedTalmud.Catalog

namespace Talmud.ExplicitLeniency
open Catalog

/- SOURCE: Eruvin 46a:3–8.
MODELING: Following Zeira’s question, compare two possible overreadings of Joshua ben Levi. A specific authority might be followed even when strict. A general leniency might be limited to equal sides. The two statements block different errors. -/

def inferred (p : Person) (specific general lenient evenSides : Prop) :=
  p=«rabbi-yehoshua-b-levi» ∧ ((specific ∧ ¬general) ∨ (lenient ∧ (specific ∨ (general ∧ evenSides))))

theorem over (l e : Prop) : (inferred «rabbi-yehoshua-b-levi» True False l e ∧ ¬inferred «rabbi-yehoshua-b-levi» True True l e) ↔ ¬l := by
  unfold inferred at *
  grind

theorem under (l e : Prop) : (inferred «rabbi-yehoshua-b-levi» True True l e ∧ ¬inferred «rabbi-yehoshua-b-levi» False True l e) ↔ l ∧ ¬e := by
  unfold inferred at *
  grind

end Talmud.ExplicitLeniency
