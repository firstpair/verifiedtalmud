import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 5b:10-13. The response about a prisoner explains why Rabbi Yohanan can aid Rabbi Hiyya bar Abba yet needs another helper.
MODEL: Represent the analogy as exclusion of self-help in these episodes, keeping the actual aid relation arbitrary. The later helper is left as a variable.
-/
namespace Talmud.PrisonerHelperDirection
open Catalog

def test (a b : Person) (help : Person → Person → Prop) := a≠b ∧ help a b

theorem criterion (help : Person → Person → Prop) (h : test «rabbi-yochanan-b-napacha» «rabbi-chiyya-b-abba» help) (u : Person) (k : test u «rabbi-yochanan-b-napacha» help) :
    u≠«rabbi-yochanan-b-napacha» ∧ ∃ x, test «rabbi-yochanan-b-napacha» x help ∧ ¬test x x help := by
  exact ⟨k.1, «rabbi-chiyya-b-abba», h, fun e => e.1 rfl⟩

theorem boundary (help : Person → Person → Prop) (h : test «rabbi-yochanan-b-napacha» «rabbi-chiyya-b-abba» help) (u : Person) (k : test u «rabbi-yochanan-b-napacha» help) (a : ∀ x y, help x y → ¬help y x) :
    u≠«rabbi-chiyya-b-abba» := by
  intro e
  subst u
  exact a _ _ h.2 k.2

end Talmud.PrisonerHelperDirection
