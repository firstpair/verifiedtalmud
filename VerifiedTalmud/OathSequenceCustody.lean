import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 35a:4. Rav Ashi reads the question as one of oath order, putting the creditor’s possession oath first.
MODEL: Use distinct instants for creditor and debtor, plus the possible emergence of collateral. Test precedence only, without guaranteeing future honesty.
-/
namespace Talmud.OathSequenceCustody
open Catalog

def test (v : Person) (c d : Nat) := v=«rav-ashi» ∧ (c<d)

theorem criterion (c d x : Nat) (h : test «rav-ashi» c d) (q : d<x) :
    c<x ∧ x-c>x-d := by
  simp [test] at * <;> grind

theorem boundary (c d x : Nat) (h : test «rav-ashi» c d) :
    test «rav-ashi» (c+x) d ↔ x<d-c := by
  simp [test] at * <;> grind

end Talmud.OathSequenceCustody
