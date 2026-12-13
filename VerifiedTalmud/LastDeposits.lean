import VerifiedTalmud.Catalog

namespace Talmud.LastDeposits
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 9:7:2.
MODELING: Zebida reports the witness condition. Rav’s observation on credibility is not treated as dispensing with witnesses. Model only the proposed direction to a third party. -/

def redirect (p : Person) (dying owns witnessed : Prop) := p=«rebbi-zevida» ∧ dying ∧ owns ∧ witnessed

theorem change (d o : Prop) : (redirect «rebbi-zevida» d o True ∧ ¬redirect «rebbi-zevida» d o False) ↔ d ∧ o := by
  unfold redirect at *
  grind

theorem joint (a b w : Prop) : redirect «rebbi-zevida» True a w ∧ redirect «rebbi-zevida» True b w ↔ a ∧ b ∧ w := by
  unfold redirect at *
  grind

end Talmud.LastDeposits
