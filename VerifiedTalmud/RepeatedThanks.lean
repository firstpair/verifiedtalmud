import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 4:10:1-4. Samuel bar Rav Isaac cites the verse in connection with repeated thanksgiving. The following distinction limits silencing to public prayer.
MODEL: Count occurrences of the doubled formula by setting. Single occurrences and the other formulae are excluded.
-/
namespace Talmud.RepeatedThanks
open Catalog

def stops (v : Person) (total privateCount : Nat) :=
  if v=«rabbi-shmuel-b-yitzhak» then total-privateCount else total

theorem combined (n p m q : Nat) (a : p≤n) (b : q≤m) :
    stops «rabbi-shmuel-b-yitzhak» (n+m) (p+q)=stops «rabbi-shmuel-b-yitzhak» n p+stops «rabbi-shmuel-b-yitzhak» m q := by
  simp [stops]; omega

theorem underdetermined (n s : Nat) :
    (∃ p, p≤n ∧ stops «rabbi-shmuel-b-yitzhak» n p=s) ↔ s≤n := by
  constructor
  · rintro ⟨p,h,k⟩; simp [stops] at k; omega
  · intro h; exact ⟨n-s,by omega,by simp [stops]; omega⟩

end Talmud.RepeatedThanks
