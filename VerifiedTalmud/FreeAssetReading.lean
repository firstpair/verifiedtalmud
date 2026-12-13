import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 51b:7. The discussion proposes reading liability under Rabbi Meir as confined to unencumbered assets.
MODEL: Measure debt d, free assets f and transferred assets t in one unit, collecting at most what is owed. Compare the hypothetical inclusion of transferred assets without asserting a priority among creditors.
-/
namespace Talmud.FreeAssetReading
open Catalog

def test (v : Person) (d f c : Nat) := v=«rabbi-meir» ∧ (c=min d f)

theorem criterion (d f c t : Nat) (q : test «rabbi-meir» d f c) :
    c<min d (f+t) ↔ f<d ∧ 0<t := by
  simp [test] at * <;> grind

theorem boundary (d f c t : Nat) (q : test «rabbi-meir» d f c) :
    min d (f+t)-c=min t (d-c) := by
  simp [test] at * <;> grind

end Talmud.FreeAssetReading
