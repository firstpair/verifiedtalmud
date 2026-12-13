import VerifiedTalmud.Catalog
/-! Shabbat 97a:12. Model the contrast used to eliminate carrying
as the subject of the height distinction. Consider whole
handbreadths strictly above or below ten. No decision about height ten. -/
namespace Talmud.KohathHeight
open Catalog

def precedent (family : Person) (h : Nat) := family = «kehat» ∧ 10 < h
def lowOnly (h : Nat) := h < 10
theorem conflict (h : Nat) (p : precedent «kehat» h) : ¬lowOnly h := by
  exact Nat.not_lt.mpr (Nat.le_of_lt p.2)
theorem cannotCarry (rule : Nat → Prop) (a : ∀ h, precedent «kehat» h → rule h) :
    ¬∀ h, rule h → lowOnly h := by
  intro b
  have t : precedent «kehat» 11 := ⟨rfl,by decide⟩
  exact conflict 11 t (b _ (a _ t))
theorem lifting (h d : Nat) :
    precedent «kehat» (h+d) ↔ 11-h ≤ d := by
  simp [precedent]
  omega

end Talmud.KohathHeight
