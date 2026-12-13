import VerifiedTalmud.Catalog
/-! 3:7:1–2. Test only the duration of the wedding attendant classification in Rav’s explanation. The Mishnah records an objection to the broader rule. -/
namespace Talmud.WeddingCompanionWeek
open Catalog

def within (p : Person) (wedding date : Nat) := p = «rav» ∧ wedding ≤ date ∧ date < wedding+7
theorem inclusive (w d : Nat) : within «rav» w d ↔ w ≤ d ∧ d ≤ w+6 := by
  simp [within]; omega
theorem overlap (a b : Nat) (h : a ≤ b) :
    (∃ d, within «rav» a d ∧ within «rav» b d) ↔ b-a < 7 := by
  constructor
  · rintro ⟨d,t,u⟩; simp [within] at t u; omega
  · intro k; exact ⟨b,by simp [within]; omega,by simp [within]⟩

end Talmud.WeddingCompanionWeek
