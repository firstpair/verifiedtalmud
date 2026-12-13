import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 37a:1-2. Abaye challenges extending the plea at Horeb to the heifer formula, distinguishing the earlier historical event.
MODEL: Track the plea at Horeb, its absence from the quoted priestly formula and a proposed general transfer. Retain the objection as unresolved.
-/
namespace Talmud.ConfessionAnalogyObjection
open Catalog

def test (v : Person) (h p t : Prop) := v=«abaye» ∧ ((t → (h → p)))

theorem criterion (h p t : Prop) (h1 : test «abaye» h p t) (a : h) (q : ¬p) :
    ¬t ∧ ¬test «abaye» h p True := by
  simp [test] at * <;> grind

theorem boundary (h p : Prop) :
    ¬test «abaye» h p True ∧ test «abaye» p h True ↔ h ∧ ¬p := by
  simp [test] at * <;> grind

end Talmud.ConfessionAnalogyObjection
