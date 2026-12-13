import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 24a:9. Rav Ashi gives alternative tests for classifying a small enclosure.
MODEL: Use one-stoop reach, absence of hiding corners and overlapping wall shadows. Compare agreement without assuming the features always correlate.
-/
namespace Talmud.EnclosureTestsDiverge
open Catalog

def test (v : Person) (r c o : Prop) := v=«rav-ashi» ∧ ((r ↔ ¬c) ∧ (¬c ↔ o))

theorem criterion (r c o p : Prop) (h : test «rav-ashi» r c o) (q : test «rav-ashi» r p o) :
    (c ↔ p) ∧ ¬test «rav-ashi» (¬r) c o := by
  simp [test] at * <;> grind

theorem boundary (r o : Prop) :
    ¬test «rav-ashi» r True o ∧ ¬test «rav-ashi» r False o ↔ (r ↔ ¬o) := by
  simp [test] at * <;> grind

end Talmud.EnclosureTestsDiverge
