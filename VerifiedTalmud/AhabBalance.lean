import VerifiedTalmud.Catalog
/-! Sanhedrin 102b:14–15. MODEL the reply to Rav Yosef in units of
two equal shares. Ahab’s support for scholars offsets one share. The account
is local to this passage, not a general measure of moral responsibility. -/
namespace Talmud.AhabBalance
open Catalog

def relief (p : Person) (whole spared : Nat) := p = «ahab» ∧ 2 * spared = whole
def scene (inciter spirit : Person) := inciter = «jezebel» ∧ spirit = «navot»
theorem balance (n k : Nat) (h : relief «ahab» n k) : n - k = k := by
  unfold relief at h
  omega
theorem remains (n k : Nat) (h : relief «ahab» n k) (hp : 0 < n) : k < n := by
  unfold relief at h
  omega
theorem exactShare (n k l : Nat) (h : relief «ahab» n k) (g : relief «ahab» n l) : k = l := by
  unfold relief at *
  omega
theorem distinguish (p : Person) : scene «jezebel» p ↔ p = «navot» ∧ ¬scene p «jezebel» := by
  simp [scene,show «jezebel» ≠ «navot» by decide]

end Talmud.AhabBalance
