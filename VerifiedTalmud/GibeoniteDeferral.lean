import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 6:7:3. Joshua leaves the status undecided and David subsequently excludes the Gibeonites.
MODEL: Follow the restored negative in the Hebrew. Treat nondecision as allowing either future choice, not as inclusion.
-/
namespace Talmud.GibeoniteDeferral
open Catalog

def test (v : Person) (i e : Prop) := v=«joshua» ∧ ¬(i ∧ e) ∨ v=«king-david» ∧ ¬i ∧ e

theorem criterion (i e : Prop) :
    test «joshua» i e ∧ ¬test «king-david» i e ↔ ¬e := by
  simp [test,«joshua»,«king-david»] at * <;> grind

theorem boundary (i : Prop) :
    test «joshua» i True ↔ test «king-david» i True := by
  simp [test,«joshua»,«king-david»] at * <;> grind

end Talmud.GibeoniteDeferral
