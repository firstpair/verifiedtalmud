import VerifiedTalmud.Catalog

namespace Talmud.LoafAnalogy
open Catalog
set_option autoImplicit false

/- For Rava's questions distinguish the analogy, a specific exclusion,
   and extension to mixtures. These are parameters, not resolutions. -/
def reading (p : Person) (exclusion extendsMix liability mixture : Prop) :=
  p = «rava» ∧ (liability ↔ ¬exclusion) ∧ (mixture ↔ extendsMix)

theorem matching (e x l m : Prop) (h : reading «rava» e x l m) :
    (l ↔ m) ↔ (x ↔ ¬e) := by unfold reading at h; grind

theorem no_transfer (l m : Prop) :
    ∃ e x, reading «rava» e x l m := by
  exact ⟨¬l,m,by simp [reading]⟩

theorem same_liability :
    ∃ e x y, reading «rava» e x False True ∧ reading «rava» e y False False :=
  ⟨True,True,False,by simp [reading]⟩

end Talmud.LoafAnalogy
