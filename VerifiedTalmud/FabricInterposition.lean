import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 103b:13-14. Ḥisda as reported by Rava requires three by three outside the garment area. The Gemara contrasts Yoḥanan.
MODEL: Ordinary rectangular cloth, not special articles. A thread is sufficient within the garment area. Compare both views outside it.
-/
namespace Talmud.FabricInterposition
open Catalog

def obstructs (v : Person) (a b : Nat) :=
  v=«rav-chisda» ∧ 3≤a ∧ 3≤b

theorem separate (a b : Nat) :
    obstructs «rav-chisda» a b ∧ ¬obstructs «rabbi-yochanan-b-napacha» a b ↔ 3≤min a b := by
  simp [obstructs,«rav-chisda»,«rabbi-yochanan-b-napacha»] <;> omega

theorem sameArea :
    ¬∃ f : Nat → Prop, ∀ a b, obstructs «rav-chisda» a b ↔ f (a*b) := by
  rintro ⟨f,h⟩; have a:=h 3 3; have b:=h 1 9; simp [obstructs] at a b; grind

end Talmud.FabricInterposition
