import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 7a:3-4. Rabbi Shimon ben Menasya distinguishes which ox belongs to the Temple in a mixed pair.
MODEL: Only one ordinary and one consecrated party. Consider two separate incidents. The ordinary owner owes the full damage done to consecrated property regardless of warning status.
-/
namespace Talmud.ConsecratedDirection
open Catalog

def award (v : Person) (targetSacred : Bool) (loss : Nat) :=
  if v=«rabbi-shimon-b-menasya» ∧ targetSacred=true then loss else 0

theorem reversal (a b : Nat) :
    award «rabbi-shimon-b-menasya» true a + award «rabbi-shimon-b-menasya» false b = award «rabbi-shimon-b-menasya» false a + award «rabbi-shimon-b-menasya» true b ↔ a=b := by
  simp [award]

theorem range (n p : Nat) :
    (∃ a b, a+b=n ∧ award «rabbi-shimon-b-menasya» true a + award «rabbi-shimon-b-menasya» false b=p) ↔ p≤n := by
  constructor
  · rintro ⟨a,b,h,k⟩; simp [award] at k; omega
  · intro h; exact ⟨p,n-p,by omega,by simp [award]⟩

end Talmud.ConsecratedDirection
