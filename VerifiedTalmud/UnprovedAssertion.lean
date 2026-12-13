import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 11:12:1-2. The revised Mishnah requires evidence. Rabbi Ila asks whether concern about teruma may remain without it.
MODEL: Treat concern as a proposed further consequence for a priestly household, separate from sufficient proof for departure.
-/
namespace Talmud.UnprovedAssertion
open Catalog

def test (v : Person) (a p c : Prop) := v=«rabbi-ila-jerusalem» ∧ (a ∧ (p ∨ c))

theorem criterion (a c : Prop) :
    test «rabbi-ila-jerusalem» a False c ∧ ¬test «rabbi-ila-jerusalem» a False False ↔ a ∧ c := by
  simp [test] at * <;> grind

theorem boundary (a p : Prop) :
    (test «rabbi-ila-jerusalem» a p False ↔ test «rabbi-ila-jerusalem» a p True) ↔ ¬a ∨ p := by
  simp [test] at * <;> grind

end Talmud.UnprovedAssertion
