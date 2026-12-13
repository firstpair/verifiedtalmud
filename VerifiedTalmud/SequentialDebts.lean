import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 30a:24-25. Rabbi Yehoshua ben Korḥa combines observations made at different times on the shared debt rationale.
MODEL: Fix two witnesses to one hundred dinars in general. Model their possible observation dates by nonempty closed intervals, without adding the sums.
-/
namespace Talmud.SequentialDebts
open Catalog

def test (v : Person) (a b c d : Nat) := v=«rabbi-yehoshua-b-korha» ∧ a≤b ∧ c≤d
def together (a b c d : Nat) := ∃ t, a≤t ∧ t≤b ∧ c≤t ∧ t≤d

theorem forcedSplit (a b c d : Nat) (h : test «rabbi-yehoshua-b-korha» a b c d) :
    ¬together a b c d ↔ b<c ∨ d<a := by
  unfold test at h; constructor
  · intro k; apply Classical.byContradiction; intro u; exact k ⟨max a c,by omega⟩
  · rintro k ⟨t,p⟩; omega

theorem extension (a b c d k : Nat) (h : test «rabbi-yehoshua-b-korha» a b c d) (p : b<c) :
    together a (b+k) c d ↔ c-b≤k := by
  unfold test at h; constructor
  · rintro ⟨t,r⟩; omega
  · intro q; exact ⟨c,by omega⟩

end Talmud.SequentialDebts
