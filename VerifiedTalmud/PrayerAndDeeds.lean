import VerifiedTalmud.Catalog
/-! 32b:1. ARGUMENT Rabbi Elazar takes Moses as a counterexample to sufficiency of great deeds without prayer. The answer in this example is limited. -/
namespace Talmud.PrayerAndDeeds
open Catalog

def caseOf (p : Person) (deeds prayer answered : Person → Prop) :=
  p = «rabbi-elazar-b-pedat» ∧ deeds «moses» ∧ (answered «moses» → prayer «moses»)

theorem need (d p a : Person → Prop) (h : caseOf «rabbi-elazar-b-pedat» d p a)
    (no : ¬ p «moses») : ¬∀ x, d x → a x := by
  intro all
  exact no (h.2.2 (all _ h.2.1))

theorem limit : ∃ d p a, caseOf «rabbi-elazar-b-pedat» d p a ∧ a «moses» ∧ ¬∀ x, p x → a x := by
  refine ⟨fun _ => True,fun _ => True,fun x => x = «moses»,⟨rfl,trivial,fun _ => trivial⟩,rfl,?_⟩
  intro all
  exact (by decide : «rabbi-elazar-b-pedat» ≠ «moses») (all _ trivial)

end Talmud.PrayerAndDeeds
