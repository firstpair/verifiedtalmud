import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 98b:11-12. Abaye allows the narrow upper ledge opposite the window when the sill completes four handbreadths.
MODEL: Hold the lower ledge at four. Depths in tenths. Test only a contrast between the part at the window and the two sides.
-/
namespace Talmud.WindowDepth
open Catalog

def contrast (v : Person) (ledge sill : Nat) :=
  v=«abaye» ∧ ledge<40 ∧ 40≤ledge+sill

theorem existence (s : Nat) :
    (∃ l, contrast «abaye» l s) ↔ 0<s := by
  constructor
  · rintro ⟨l,h⟩; unfold contrast at h; omega
  · intro h; exact ⟨39,rfl,by omega,by omega⟩

theorem transfer (l s x : Nat) (k : x≤s) (h : contrast «abaye» l s) :
    contrast «abaye» (l+x) (s-x) ↔ x<40-l := by
  simp [contrast] at *; omega

end Talmud.WindowDepth
