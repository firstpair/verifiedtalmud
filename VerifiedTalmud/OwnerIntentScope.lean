import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 5:2:4. Rabbi Jeremiah’s owner-specific verse prompts a challenge concerning an act unnecessary for expiation.
MODEL: Test the initial broad reading against the answer limiting it to indispensable acts. The answer need not be his.
-/
namespace Talmud.OwnerIntentScope
open Catalog

def test (v : Person) (a e u : Prop) := v=«rabbi-yirmeyah» ∧ (a ∧ (u → e))

theorem criterion (a e : Prop) :
    test «rabbi-yirmeyah» a e False ∧ ¬test «rabbi-yirmeyah» a e True ↔ a ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (a u : Prop) :
    (test «rabbi-yirmeyah» a True u ↔ test «rabbi-yirmeyah» a False u) ↔ ¬a ∨ ¬u := by
  simp [test] at * <;> grind

end Talmud.OwnerIntentScope
