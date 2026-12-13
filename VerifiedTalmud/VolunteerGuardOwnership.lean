import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 118a:17-19. Rabbah reads Rabbi Yose’s volunteer watch through acquisition by looking.
MODEL: On the suggested reading the community gathers the grain later. A prior private acquisition blocks this route unless viewing was already for the community through payment.
-/
namespace Talmud.VolunteerGuardOwnership
open Catalog

def test (v w : Person) (a p g : Prop) := v=«rabbah-b-nachmani» ∧ w=«rabbi-yose-b-chalafta» ∧ ((a ∧ p) ∨ (¬a ∧ g))

theorem criterion (p g : Prop) :
    test «rabbah-b-nachmani» «rabbi-yose-b-chalafta» False p g ∧ ¬test «rabbah-b-nachmani» «rabbi-yose-b-chalafta» True p g ↔ g ∧ ¬p := by
  simp [test,«rabbah-b-nachmani»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (p g : Prop) :
    (test «rabbah-b-nachmani» «rabbi-yose-b-chalafta» False p g ↔ test «rabbah-b-nachmani» «rabbi-yose-b-chalafta» True p g) ↔ (p ↔ g) := by
  simp [test,«rabbah-b-nachmani»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.VolunteerGuardOwnership
