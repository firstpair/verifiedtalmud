import VerifiedTalmud.Catalog
/-! 2:1:4. Preserve both readings of the bracketed words in Abbahu’s report. Restrict to a listener who knows the other language. Test a necessary condition for reading on behalf of others, not sufficiency. -/
namespace Talmud.MegillahBilingual
open Catalog

def foreignReading (reporter source : Person) (includeVariant hebrew : Prop) :=
  reporter = «rabbi-abahu» ∧ source = «rabbi-elazar-b-pedat» ∧ (¬ hebrew ∨ includeVariant)

theorem variantMatters (hebrew : Prop) :
    foreignReading «rabbi-abahu» «rabbi-elazar-b-pedat» True hebrew ∧ ¬ foreignReading «rabbi-abahu» «rabbi-elazar-b-pedat» False hebrew ↔ hebrew := by
  simp [foreignReading]

theorem robust (hebrew : Prop) :
    (∀ v : Prop, foreignReading «rabbi-abahu» «rabbi-elazar-b-pedat» v hebrew) ↔ ¬ hebrew := by
  simp [foreignReading]
  exact ⟨fun k => (k False).resolve_right id, fun h _ => Or.inl h⟩

theorem actsForOthers (v h : Prop) (eligible : Prop)
    (necessary : eligible → foreignReading «rabbi-abahu» «rabbi-elazar-b-pedat» v h) (bilingual : h) (yes : eligible) : v := by
  exact (necessary yes).2.2.resolve_left (fun no => no bilingual)

end Talmud.MegillahBilingual
