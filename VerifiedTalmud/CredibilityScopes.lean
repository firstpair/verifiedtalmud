import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 135a:2. Rava proposes distinct temporal scopes for contrary reports of Yohanan. Abaye resists relying on that answer at 135a:3.
MODEL: Positive and negative reports concern a prospective or retrospective claim. Treat credibility as a function of scope alone only for the consistency test.
-/
namespace Talmud.CredibilityScopes
open Catalog

def agrees (report : Person) (credible : Bool → Prop) (prospective : Bool) :=
  if report = «rav-hiyya-b-abba» then credible prospective else ¬ credible prospective

theorem reconciliation (x y : Bool) :
    (∃ c, agrees «rav-hiyya-b-abba» c x ∧ agrees «rav-yitzhak-b-yosef» c y) ↔
      x ≠ y := by
  simp [agrees, «rav-hiyya-b-abba», «rav-yitzhak-b-yosef»]
  constructor
  · rintro ⟨c,h,k⟩ rfl
    exact k h
  · exact fun h => ⟨fun b => x = b,rfl,h⟩

theorem forced (c : Bool → Prop) (p : agrees «rav-hiyya-b-abba» c true)
    (n : agrees «rav-yitzhak-b-yosef» c false) : ∀ b, c b ↔ b = true := by
  simp [agrees, «rav-hiyya-b-abba», «rav-yitzhak-b-yosef»] at *
  grind

theorem alternative : ∃ c, agrees «rav-hiyya-b-abba» c false ∧
    agrees «rav-yitzhak-b-yosef» c true ∧ ¬ c true := by
  exact ⟨fun b => b = false,by simp [agrees, «rav-hiyya-b-abba», «rav-yitzhak-b-yosef»]⟩

end Talmud.CredibilityScopes
