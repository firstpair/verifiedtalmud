import VerifiedTalmud.Catalog

namespace Talmud.AnnouncementAudience
open Catalog

/- SOURCE: Kiddushin 81a:4–5.
MODELING: Model Rav Ashi's objection to relying on an announcement as a comparison of audiences. Observers hear the initial report and informed hear the clarification. Both counts their intersection. -/

def audience (p : Person) (observers : Nat) (informed : Nat) (both : Nat) := p=«rav-ashi» ∧ both≤observers ∧ both≤informed

def gap (observers : Nat) (both : Nat) := observers-both

theorem necessaryReach (observers : Nat) (informed : Nat) (both : Nat) : audience «rav-ashi» observers informed both → gap observers both=0 → observers≤informed := by
  unfold audience gap at *
  grind

theorem equalNumbersInsufficient (observers : Nat) (informed : Nat) (both : Nat) : audience «rav-ashi» observers informed both → observers=informed → both+1=observers → gap observers both=1 ∧ informed-both=1 := by
  unfold audience gap at *
  grind

end Talmud.AnnouncementAudience
