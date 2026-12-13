import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 51a:5-9. Huna's deed-alone argument meets Naḥman’s citation of Shmuel. The baraita is explained by poor quality or gift intent.
MODEL: Assume a valid writing. Compare two alternative grounds for dispensing with payment in an apparent sale.
-/
namespace Talmud.DeedException
open Catalog

def acquired (v : Person) (paid poor gift : Prop) :=
  paid ∨ (if v=«rav-nachman-b-yaakov» then poor else gift)

theorem both (p q g : Prop) :
    acquired «rav-nachman-b-yaakov» p q g ∧ acquired «rav-ashi» p q g ↔ p ∨ q ∧ g := by
  simp [acquired,«rav-nachman-b-yaakov»,«rav-ashi»]; grind

theorem split (p q g : Prop) :
    (acquired «rav-nachman-b-yaakov» p q g ∧ ¬acquired «rav-ashi» p q g) ↔ ¬p ∧ q ∧ ¬g := by
  simp [acquired,«rav-nachman-b-yaakov»,«rav-ashi»]; grind

end Talmud.DeedException
