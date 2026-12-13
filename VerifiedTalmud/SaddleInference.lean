import VerifiedTalmud.Catalog

namespace Talmud.SaddleInference
open Catalog

/- SOURCE: Shabbat 53a:4–5.
MODELING: Asi bar Natan challenges the cloth permission attributed to Hiyya bar Ashi. The separate comparative premise belongs to the challenge, not the respondent. -/

def permission (p : Person) (cloth : Prop) := p=«rav-chiya-b-ashi» ∧ cloth

theorem distinctionForced (cloth : Prop) (saddle : Prop) (removeByHand : Prop) : permission «rav-chiya-b-ashi» cloth → (saddle → removeByHand) → ¬removeByHand → (cloth ∧ ¬saddle) := by
  unfold permission at *
  grind

theorem parityCost (cloth : Prop) (saddle : Prop) (removeByHand : Prop) : permission «rav-chiya-b-ashi» cloth → (saddle → removeByHand) → (cloth ↔ saddle) → removeByHand := by
  unfold permission at *
  grind

end Talmud.SaddleInference
