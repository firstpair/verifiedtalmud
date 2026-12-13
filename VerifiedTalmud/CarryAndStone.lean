import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 82b:2-4. Rabba places the dispute over a heavy stone and Rabbi Elazar over carrying.
MODEL: Compare the two reconstructions of Rabbi Akiva versus the Sages on these routes only.
-/
namespace Talmud.CarryAndStone
open Catalog

def test (v : Person) (akiva stone : Prop) := if v=«rabbah-b-nachmani» then ¬stone ∨ akiva else ¬stone ∧ akiva

theorem distinguish (a s : Prop) :
    (test «rabbah-b-nachmani» a s ∧ ¬test «rabbi-elazar-b-pedat» a s) ↔ (a ↔ s) := by
  simp [test,«rabbah-b-nachmani»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem opposite (s : Prop) :
    ¬((test «rabbah-b-nachmani» True s ↔ test «rabbah-b-nachmani» False s) ↔ (test «rabbi-elazar-b-pedat» True s ↔ test «rabbi-elazar-b-pedat» False s)) := by
  simp [test,«rabbah-b-nachmani»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.CarryAndStone
