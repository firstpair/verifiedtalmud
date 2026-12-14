import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 131a:3-6. Rabbi Yehuda HaNasi retracts his reply to Rabbi Natan using the absence of recourse to sold property.
MODEL: Assume the two proposed readings exhaust the alternatives. Gift wording implies recourse. The converse is left unassumed.
-/
namespace Talmud.SonsLienRetraction
open Catalog

def test (v w : Person) (g i r : Prop) := v=«rabi» ∧ w=«rabbi-natan-habavli» ∧ (¬(g ↔ i) ∧ (g → r))

theorem criterion (g i : Prop) :
    test «rabi» «rabbi-natan-habavli» g i False ↔ ¬g ∧ i := by
  simp [test,«rabi»,«rabbi-natan-habavli»] at * <;> grind

theorem boundary (g i : Prop) (q : test «rabi» «rabbi-natan-habavli» g i True) :
    test «rabi» «rabbi-natan-habavli» g i False ↔ i := by
  simp [test,«rabi»,«rabbi-natan-habavli»] at * <;> grind

end Talmud.SonsLienRetraction
