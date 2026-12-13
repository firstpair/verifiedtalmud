import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 99b:6-7. Rav Naḥman explains proximity to the roof. The corroborating teaching permits catching above ten within three without contact.
MODEL: Consider just this vertical configuration, in tenths of a handbreadth, with the hand below or level with the roof.
-/
namespace Talmud.GutterHeights
open Catalog

def nearRoof (v : Person) (roof hand : Nat) :=
  v=«rav-nachman-b-yaakov» ∧ hand≤roof ∧ roof-hand<30 ∧ 100<hand

theorem commonHeight (a b : Nat) (h : a≤b) :
    (∃ x, nearRoof «rav-nachman-b-yaakov» a x ∧ nearRoof «rav-nachman-b-yaakov» b x) ↔ 100<a ∧ b-a<30 := by
  constructor
  · rintro ⟨x,u,v⟩; unfold nearRoof at *; omega
  · intro k; exact ⟨a,by simp [nearRoof]; omega⟩

theorem lowest (a x : Nat) :
    nearRoof «rav-nachman-b-yaakov» a x ∧ ¬nearRoof «rav-nachman-b-yaakov» a (x-1) ↔ 100<a ∧ x=max 101 (a-29) := by
  simp [nearRoof]; omega

end Talmud.GutterHeights
