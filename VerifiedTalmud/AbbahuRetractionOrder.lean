import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:2:4. Rabbi Abbahu’s revised disposition looks to which party withdraws.
MODEL: Assume a single withdrawing party and model only responsibility for giving under the final judicial disposition, distinct from proof of the original payment.
-/
namespace Talmud.AbbahuRetractionOrder
open Catalog

def test (v : Person) (h m x y : Prop) := v=«rabbi-abahu» ∧ ((h ∨ m) ∧ ¬(h ∧ m) ∧ (h → x) ∧ (m → y) ∧ ¬(x ∧ y))

theorem criterion (h m x y : Prop) (q : test «rabbi-abahu» h m x y) :
    (x ↔ ¬m) ∧ (y ↔ ¬h) := by
  simp [test] at * <;> grind

theorem boundary (h m x y : Prop) (q : test «rabbi-abahu» h m x y) :
    test «rabbi-abahu» m h y x ∧ ¬test «rabbi-abahu» m h x y := by
  simp [test] at * <;> grind

end Talmud.AbbahuRetractionOrder
