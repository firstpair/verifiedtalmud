import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 28a:15-19. Rabbi Yehoshua ben Korḥa offers Rabbi Yehuda HaNasi a blessing of half his days and asks about successors.
MODEL: Compare exact half and full longevity against a hypothetical succession deadline. No dates or actual lifespans are inferred.
-/
namespace Talmud.SuccessionBlessing
open Catalog

def test (v : Person) (hearer : Person) (life term : Nat) := v=«rabbi-yehoshua-b-korha» ∧ hearer=«rabi» ∧ life=2*term

theorem opportunity (l n d : Nat) (h : test «rabbi-yehoshua-b-korha» «rabi» l n) :
    (n<d ∧ ¬l<d) ↔ l<2*d ∧ d≤l := by
  simp [test,«rabbi-yehoshua-b-korha»,«rabi»] at * <;> omega

theorem window (l n : Nat) (h : test «rabbi-yehoshua-b-korha» «rabi» l n) :
    (∃ d, n<d ∧ d≤l) ↔ 0<l := by
  constructor
  · rintro ⟨d,p⟩; omega
  · intro p; unfold test at h; exact ⟨l,by omega⟩

end Talmud.SuccessionBlessing
