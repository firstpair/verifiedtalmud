import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 1:1:2. Ḥiyya mentions even fifty and Bar Kappara even a hundred against the hall’s forty-cubit height.
MODEL: Treat these examples as lower bounds on the height allowed, not absolute ceilings. Test how much a proposed forty-cubit cap needs extending.
-/
namespace Talmud.HallAnalogyCeiling
open Catalog

def test (v : Person) (extension : Nat) := v=«rabbi-chiyya» ∧ 50≤40+extension ∨ v=«bar-kappara» ∧ 100≤40+extension

theorem criterion (k : Nat) :
    test «rabbi-chiyya» k ∧ ¬test «bar-kappara» k ↔ 10≤k ∧ k<60 := by
  simp [test,«rabbi-chiyya»,«bar-kappara»] at * <;> grind

theorem boundary (k l : Nat) (_h : test «rabbi-chiyya» k) (_n : ¬test «bar-kappara» k) :
    test «bar-kappara» (k+l) ↔ 60-k≤l := by
  simp [test,«rabbi-chiyya»,«bar-kappara»] at * <;> grind

end Talmud.HallAnalogyCeiling
