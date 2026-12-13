import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 4b:8-9. Rava challenges the arrogance reading on both the adjective and the direction of the hunt.
MODEL: Represent a proposed repair by fitting the pride description and matching the proposed subject and object. These are Rava’s linguistic objections, not a judgment about actual conduct.
-/
namespace Talmud.PreciousLifeObjections
open Catalog

def test (v : Person) (a d : Prop) := v=«rava» ∧ (a ∧ d)

theorem criterion (a d : Prop) :
    ¬test «rava» a d ∧ test «rava» True d ↔ ¬a ∧ d := by
  simp [test] at * <;> grind

theorem boundary (a d : Prop) :
    ¬test «rava» True d ∧ ¬test «rava» a True ↔ ¬a ∧ ¬d := by
  simp [test] at * <;> grind

end Talmud.PreciousLifeObjections
