import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 121a:10. Abaye specifies visibility in all four directions. Compare Meir and the Sages (121a:9), and Rav Ashi's rejected exception (121a:17).
MODEL: one vantage, all other evidentiary requirements held fixed.
-/
namespace Talmud.ShoreVisibility
open Catalog

def bounded (v : Person) (see : Fin 4 → Prop) :=
  v = «abaye» ∧ ∀ i, see i

theorem possibleEscape (see : Fin 4 → Prop) :
    ¬ bounded «abaye» see ↔ ∃ exit : Fin 4, ¬ see exit := by
  simp [bounded]

theorem separateViews :
    ∃ see : Fin 4 → Fin 4 → Prop,
      (∀ shore, ∃ station, see station shore) ∧ ¬ ∃ station, bounded «abaye» (see station) := by
  refine ⟨fun a b => a = b, fun i => ⟨i,rfl⟩, ?_⟩
  rintro ⟨s,_,h⟩
  have a := h 0
  have b := h 1
  omega

def proposed (v : Person) (scholar : Prop) := v = «rav-ashi» ∧ scholar

theorem scope (scholar remarried : Prop) :
    ((remarried ∨ proposed «rav-ashi» scholar) ∧ ¬remarried) ↔
      scholar ∧ ¬remarried := by
  simp [proposed]
  grind

end Talmud.ShoreVisibility
