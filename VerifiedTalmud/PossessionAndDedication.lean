import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 7a:4-6. Naḥman’s court-recovery criterion is challenged with Yoḥanan’s movable case. The reply distinguishes land.
MODEL: Assume title without despair. For a judicially recoverable parcel treat legal control as possession, unlike an unrecovered movable.
-/
namespace Talmud.PossessionAndDedication
open Catalog

def passes (v : Person) (recover land held : Prop) :=
  recover ∧ (v=«rabbi-yochanan-b-napacha» → land ∨ held)

theorem objection (r l h : Prop) :
    passes «rav-nachman-b-yaakov» r l h ∧ ¬passes «rabbi-yochanan-b-napacha» r l h ↔ r ∧ ¬l ∧ ¬h := by
  simp [passes,«rav-nachman-b-yaakov»,«rabbi-yochanan-b-napacha»]; grind

theorem uniform (l h : Prop) :
    (∀ r, passes «rav-nachman-b-yaakov» r l h ↔ passes «rabbi-yochanan-b-napacha» r l h) ↔ l ∨ h := by
  constructor
  · intro k; simpa [passes,«rav-nachman-b-yaakov»,«rabbi-yochanan-b-napacha»] using k True
  · intro k r; simp [passes,k]

end Talmud.PossessionAndDedication
