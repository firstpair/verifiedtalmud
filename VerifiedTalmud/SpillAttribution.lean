import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 30a:4-6. Rav distinguishes soiled clothes from bodily loss caused by the ground. Rav Huna’s mud challenge is answered by absorption.
MODEL: Only the absorbed-water case. Nonnegative independent sums for staining and bodily injury. A full-loss comparator is hypothetical.
-/
namespace Talmud.SpillAttribution
open Catalog

def award (v : Person) (clothes bodily : Nat) (full : Bool) :=
  clothes + if full || v≠«rav» then bodily else 0

theorem identified (c b u w : Nat) (h : c+b=u+w) :
    award «rav» c b false < award «rav» u w false ↔ w<b := by
  simp [award]; omega

theorem indeterminate (n : Nat) :
    (∃ c b, award «rav» c b true=n ∧ award «rav» c b false≠n) ↔ 0<n := by
  constructor
  · rintro ⟨c,b,h,k⟩; simp [award] at *; omega
  · intro h; exact ⟨0,n,by simp [award]; omega⟩

end Talmud.SpillAttribution
