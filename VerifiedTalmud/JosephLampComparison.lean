import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 16b:7. Benjamin bar Yefet reports Rabbi Elazar’s reading of Joseph’s comparison of ten lamps and one.
MODEL: As a model of the rhetorical inference use a common positive per-lamp capacity c and resistance r. Ten lamps fail even against one. This assumes additive homogeneous strengths.
-/
namespace Talmud.JosephLampComparison
open Catalog

def test (v w : Person) (c r : Nat) := v=«rebbi-benjamin-bar-jephet» ∧ w=«rabbi-elazar-b-pedat» ∧ (0<c ∧ 10*c<r)

theorem criterion (c r : Nat) (h : test «rebbi-benjamin-bar-jephet» «rabbi-elazar-b-pedat» c r) :
    c<10*r ∧ 99*c<10*r-c := by
  simp [test,«rebbi-benjamin-bar-jephet»,«rabbi-elazar-b-pedat»] at * <;> omega

theorem boundary (c r m n : Nat) (h : test «rebbi-benjamin-bar-jephet» «rabbi-elazar-b-pedat» c r) (q : m≤10*c) (k : r≤n) :
    m<n ∧ m+9*c<10*n := by
  simp [test,«rebbi-benjamin-bar-jephet»,«rabbi-elazar-b-pedat»] at * <;> omega

end Talmud.JosephLampComparison
