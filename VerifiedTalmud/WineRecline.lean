import VerifiedTalmud.Catalog

namespace Talmud.WineRecline
open Catalog
set_option autoImplicit false

/- Versions of Rav for wine: the first allows an established group,
   the second relies on the bread group. Only the two given replies. -/
def reconciles (p : Person) (staying bread first second : Prop) :=
  p = «rav» ∧ (first ↔ staying) ∧ (second ↔ bread)

theorem distinguish (s b x y : Prop) (h : reconciles «rav» s b x y) :
    (x ↔ y) ↔ (s ↔ b) := by
  unfold reconciles at h
  grind

theorem two_scenes (first second : Bool → Prop)
    (h : ∀ b : Bool, reconciles «rav» (b = true) (b = true) (first b) (second b)) :
    (∀ b, first b ↔ second b) ∧ ¬first false ∧ second true := by
  exact ⟨fun b => (distinguish _ _ _ _ (h b)).mpr Iff.rfl,
    fun f => Bool.noConfusion ((h false).2.1.mp f),(h true).2.2.mpr rfl⟩

theorem separate_wine (x y : Prop) (h : reconciles «rav» True False x y) :
    x ∧ ¬y := ⟨h.2.1.mpr trivial,fun v => h.2.2.mp v⟩

end Talmud.WineRecline
