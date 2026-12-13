import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 3:8:3. The initial inference from Rabbi Meir’s timetable counts two affected loaves. Jacob bar Sosai counts only one even there.
MODEL: Contrast the two readings of delayed immersion with the common one-loaf immediate case. Leave the qualification about doubtful liquids open.
-/
namespace Talmud.TableImmersionDifference
open Catalog

def test (v : Person) (delay : Prop) (count : Nat) := v=«rabbi-meir» ∧ (delay ∧ count=2 ∨ ¬delay ∧ count=1) ∨ v=«rebbi-jacob-b-sosai» ∧ count=1

theorem criterion (d : Prop) (c : Nat) :
    test «rabbi-meir» d c ∧ test «rebbi-jacob-b-sosai» d c ↔ ¬d ∧ c=1 := by
  simp [test,«rabbi-meir»,«rebbi-jacob-b-sosai»] at * <;> grind

theorem boundary (d : Prop) (a b : Nat) (_a : test «rabbi-meir» d a) (_b : test «rebbi-jacob-b-sosai» d b) :
    a=b+1 ↔ d := by
  simp [test,«rabbi-meir»,«rebbi-jacob-b-sosai»] at * <;> grind

end Talmud.TableImmersionDifference
