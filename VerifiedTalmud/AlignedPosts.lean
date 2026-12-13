import VerifiedTalmud.Catalog

namespace Talmud.AlignedPosts
open Catalog

/- SOURCE: Eruvin 9b:1–2.
MODELING: Assume a four-cubit run as in Ashi’s reconstruction and represent the largest of its gaps in integral subdivisions of a handbreadth. Follow the strict phrase פחות פחות מארבעה. The sages use three handbreadths. -/

def extra (p : Option Person) (scale gap : Nat) :=
  gap < (if p=some «rabban-shimon-b-gamliel-(ii)» then 4*scale else 3*scale)

theorem gap (s n : Nat) : (extra (some «rabban-shimon-b-gamliel-(ii)») s n ∧ ¬extra none s n) ↔ 3*s≤n ∧ n<4*s := by
  simp [extra]; omega

theorem combine (s a b : Nat) : (extra (some «rabban-shimon-b-gamliel-(ii)») s (max a b) ∧ ¬extra none s (max a b)) ↔ a<4*s ∧ b<4*s ∧ (3*s≤a ∨ 3*s≤b) := by
  rw [gap]; omega

theorem single (n : Nat) : (extra (some «rabban-shimon-b-gamliel-(ii)») 1 n ∧ ¬extra none 1 n) ↔ n=3 := by
  rw [gap]; omega

end Talmud.AlignedPosts
