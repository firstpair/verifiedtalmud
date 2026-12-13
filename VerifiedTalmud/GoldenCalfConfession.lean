import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 86b:14. Rabbi Yehuda ben Bava requires specifying the sin, while Rabbi Akiva can explain Moses’s detail as pleading mitigation.
MODEL: Test the evidential inference, not the permissibility of explicit confession. The observed detail must have an explanation within the two proposed grounds.
-/
namespace Talmud.GoldenCalfConfession
open Catalog

def test (v : Person) (d m : Prop) := v=«rabbi-yehudah-b-bava» ∧ d ∨ v=«rabbi-akiva» ∧ (d ∨ m)

theorem criterion (d m : Prop) :
    test «rabbi-akiva» d m ∧ ¬test «rabbi-yehudah-b-bava» d m ↔ ¬d ∧ m := by
  simp [test,«rabbi-yehudah-b-bava»,«rabbi-akiva»] at * <;> grind

theorem boundary (d m : Prop) (q : test «rabbi-akiva» d m) :
    test «rabbi-akiva» (¬d) m ∧ test «rabbi-akiva» d (¬m) ↔ d ∧ m := by
  simp [test,«rabbi-yehudah-b-bava»,«rabbi-akiva»] at * <;> grind

end Talmud.GoldenCalfConfession
