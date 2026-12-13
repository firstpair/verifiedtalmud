import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 87a:3-4. Abaye derives the width of a balcony near a wall under Ḥananya ben Akavya.
MODEL: Use tenths of a handbreadth, length fixed at four cubits and the English geometric interpretation. A gap below three combines with a cutout to give four, leaving ten.
-/
namespace Talmud.WallBalcony
open Catalog

def geometry (v : Person) (gap width : Nat) :=
  v=«abaye» ∧ gap<30 ∧ 40-gap+100≤width

theorem limit (w : Nat) :
    (∃ g, geometry «abaye» g w) ↔ 110<w := by
  constructor
  · rintro ⟨g,h⟩; unfold geometry at h; omega
  · intro h; exact ⟨29,rfl,by decide,by omega⟩

theorem forced (g w : Nat) (k : geometry «abaye» g w) (h : w≤111) :
    g=29 ∧ w=111 ∧ 40-g=11 := by
  unfold geometry at k; omega

end Talmud.WallBalcony
