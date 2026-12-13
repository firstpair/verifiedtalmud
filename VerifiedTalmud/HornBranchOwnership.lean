import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 12:2:2. Rabbi Elazar and Rabbi Hoshaia diverge on the horn. The lulav is disqualified by all.
MODEL: Count disputed horns and palm branches of the stated provenance. Compare only the specified disqualification.
-/
namespace Talmud.HornBranchOwnership
open Catalog

def test (v : Person) (horns palms rejected : Nat) := v=«rabbi-elazar-b-pedat» ∧ rejected=palms ∨ v=«rabbi-oshaya» ∧ rejected=horns+palms

theorem criterion (h p a b : Nat) (q : test «rabbi-elazar-b-pedat» h p a) (k : test «rabbi-oshaya» h p b) :
    b-a=h ∧ a=p := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-oshaya»] at * <;> grind

theorem boundary (h p a b : Nat) (q : test «rabbi-elazar-b-pedat» h p a) (k : test «rabbi-oshaya» h p b) :
    2*a<b ↔ p<h := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-oshaya»] at * <;> grind

end Talmud.HornBranchOwnership
