import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 9b:1-3. Rabbi Zeira bases embellishment on the mitzva’s price. Rav Ashi leaves the third’s denominator unresolved.
MODEL: Compare possible ceilings in integral currency without selecting an answer. At most one third of the base or of the enhanced total.
-/
namespace Talmud.EmbellishmentThird
open Catalog

def within (asker : Person) (outer : Bool) (base extra : Nat) :=
  asker=«rav-ashi» ∧ 3*extra ≤ base + if outer then extra else 0

theorem dispute (p x : Nat) :
    within «rav-ashi» true p x ∧ ¬within «rav-ashi» false p x ↔ p/3<x ∧ x≤p/2 := by
  simp [within]; omega

theorem existence (p : Nat) :
    (∃ x, within «rav-ashi» true p x ∧ ¬within «rav-ashi» false p x) ↔ p=2 ∨ 4≤p := by
  simp only [dispute]; constructor
  · rintro ⟨x,h,k⟩; omega
  · intro h; exact ⟨p/2,by omega,by omega⟩

end Talmud.EmbellishmentThird
