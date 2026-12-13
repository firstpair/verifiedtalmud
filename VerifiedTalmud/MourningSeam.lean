import VerifiedTalmud.Catalog
/-! Jerusalem Moed Katan 3:8:3–4. The first dispute is
whether a valid tear must break the neckband. Distinguish that question
from the later permission to mend the garment permanently. -/
namespace Talmud.MourningSeam
open Catalog

def accepted (p : Person) (parent broken : Prop) :=
  (p = «rabbi-meir» ∧ (parent → broken)) ∨ (p = «rabbi-yehudah-b-ilai» ∧ broken)
theorem disputed (a b : Prop) : accepted «rabbi-meir» a b ∧ ¬accepted «rabbi-yehudah-b-ilai» a b ↔ ¬a ∧ ¬b := by
  have : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold accepted
  grind
theorem parents (b : Prop) : accepted «rabbi-meir» True b ↔ accepted «rabbi-yehudah-b-ilai» True b := by
  simp [accepted, show «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» by decide,show «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» by decide]
def mend (p : Person) (parent : Prop) (days : Nat) := p = «rabbi-natan-habavli» ∧ ¬parent ∧ 30 ≤ days
theorem delay (a : Prop) (d k : Nat) : mend «rabbi-natan-habavli» a (d+k) ∧ ¬mend «rabbi-natan-habavli» a d ↔
    ¬a ∧ d < 30 ∧ 30-d ≤ k := by
  unfold mend
  by_cases h : a <;> simp [h]
  omega
theorem never (a : Prop) : (∀ d, ¬mend «rabbi-natan-habavli» a d) ↔ a := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro h'
    exact h 30 ⟨rfl,h',by decide⟩
  · intro h d k
    exact k.2.1 h

end Talmud.MourningSeam
