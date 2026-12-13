import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 62b:4-5. Rav Ashi rejects a transfer from an empty flask to food below the threshold because the former contains no substance.
MODEL: Compare that proposed transfer with his distinction only below a positive food threshold.
-/
namespace Talmud.EmptyVesselCountercase
open Catalog

def test (v : Person) (quantity limit : Nat) (transfer : Prop) := v=«rav-ashi» ∧ quantity<limit ∧ (transfer ∨ quantity=0)

theorem criterion (q l : Nat) :
    test «rav-ashi» q l True ∧ ¬test «rav-ashi» q l False ↔ 0<q ∧ q<l := by
  simp [test] at * <;> grind

theorem boundary (l : Nat) :
    test «rav-ashi» 1 l True ∧ ¬test «rav-ashi» 1 l False ↔ 2≤l := by
  simp [test] at * <;> grind

end Talmud.EmptyVesselCountercase
