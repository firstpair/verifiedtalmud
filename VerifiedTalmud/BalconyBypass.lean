import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 8:8:6. Rabbi Abbahu reports the distinction between passage through a hole and use outside.
MODEL: Test the middle balcony obstruction for a route between outer levels. Distinguish a bypass from a passage through the intermediate aperture.
-/
namespace Talmud.BalconyBypass
open Catalog

def test (v : Person) (m a h : Prop) := v=«rabbi-abahu» ∧ (m ∧ a ∧ ¬h)

theorem criterion (m a : Prop) :
    test «rabbi-abahu» m a False ∧ ¬test «rabbi-abahu» m a True ↔ m ∧ a := by
  simp [test] at * <;> grind

theorem boundary (m h : Prop) :
    (test «rabbi-abahu» m True h ↔ test «rabbi-abahu» m False h) ↔ (m → h) := by
  simp [test] at * <;> grind

end Talmud.BalconyBypass
