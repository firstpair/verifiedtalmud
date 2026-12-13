import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 9b:1-2. The specific-intent question compares the betrothal document either with divorce or with money and selects the former.
MODEL: Track a valid intended instrument under the proposed requirement. Take the alternative model to impose no such restriction. The Hebrew here leaves the questioner implicit.
-/
namespace Talmud.InstrumentAnalogyChoice
open Catalog

def test (d i : Prop) := d → i

theorem criterion (d i : Prop) :
    ¬test d i ∧ test False i ↔ d ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (d i : Prop) :
    test d i ∧ test (¬d) i ↔ i := by
  simp [test] at * <;> grind

end Talmud.InstrumentAnalogyChoice
