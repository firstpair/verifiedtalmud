import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 20b:13. Rava and Rabba bar Rav Huna offer different purposes in 20b:12. The test case is lost or impure meat.
MODEL: assume all other conditions, including the continued availability of the evening portions. Test the proposals before the objection in 20b:14.
-/
namespace Talmud.FestivalPurpose
open Catalog

def allowed (v : Person) (lost unclean : Prop) :=
  (v = «rava» ∧ ¬lost ∧ ¬unclean) ∨ v = «rabbah-b-rav-huna»

theorem exactTest (l u : Prop) :
    (allowed «rabbah-b-rav-huna» l u ∧ ¬allowed «rava» l u) ↔ l ∨ u := by
  simp [allowed,«rava»,«rabbah-b-rav-huna»]
  grind

theorem observations {α : Type} (l u : α → Prop) :
    (∀ a, allowed «rava» (l a) (u a) ↔ allowed «rabbah-b-rav-huna» (l a) (u a)) ↔
    (¬∃ a, l a) ∧ (¬∃ a, u a) := by
  simp [allowed,«rava»,«rabbah-b-rav-huna»]
  grind

theorem indistinct :
    ¬ ∃ f : Prop → Prop → Prop, ∀ l u,
      f (allowed «rava» l u) (allowed «rabbah-b-rav-huna» l u) ↔ l := by
  rintro ⟨f,h⟩
  have a := h True False
  have b := h False True
  simp [allowed,«rava»,«rabbah-b-rav-huna»] at a b
  exact b a

end Talmud.FestivalPurpose
