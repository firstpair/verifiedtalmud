import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 86b:17. Rabbi Hama dates Abraham’s visit to the third day.
MODEL: Compare inclusive day numbering in the Hebrew with reading the English third day after as three full days later. Neither determines elapsed hours.
-/
namespace Talmud.AbrahamVisitDay
open Catalog

def test (v w : Person) (a : Prop) (s x : Nat) := v=«rabbi-hama-b-r-hanina» ∧ w=«abraham» ∧ ((a ∧ x=s+2 ∨ ¬a ∧ x=s+3))

theorem criterion (s x : Nat) (h : test «rabbi-hama-b-r-hanina» «abraham» True s x) :
    test «rabbi-hama-b-r-hanina» «abraham» False s (x+1) ∧ ¬test «rabbi-hama-b-r-hanina» «abraham» False s x := by
  simp [test,«rabbi-hama-b-r-hanina»,«abraham»] at * <;> grind

theorem boundary (s x y : Nat) (h : test «rabbi-hama-b-r-hanina» «abraham» True s x) (q : test «rabbi-hama-b-r-hanina» «abraham» False y x) :
    s=y+1 := by
  simp [test,«rabbi-hama-b-r-hanina»,«abraham»] at * <;> grind

end Talmud.AbrahamVisitDay
