import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 24a:31-32. Moses speaks of being lost among the nations and Isaiah of the lost returning, followed by the analogy to something sought.
MODEL: Test coexistence rather than revocation. Let m and i mark imposing the loss and return clauses, l loss, r return of those lost, and p the additional thesis that loss is permanent.
-/
namespace Talmud.ExileLossReturn
open Catalog

def test (v w : Person) (m i l r p : Prop) := v=«moses» ∧ w=«isaiah» ∧ ((m → l) ∧ (i → l ∧ r) ∧ (p ∧ l → ¬r))

theorem criterion (l r p : Prop) :
    test «moses» «isaiah» True True l r p ↔ l ∧ r ∧ ¬p := by
  simp [test,«moses»,«isaiah»] at * <;> grind

theorem boundary (m l r p : Prop) (q : test «moses» «isaiah» m False l r p) :
    test «moses» «isaiah» m True l r p ↔ l ∧ r := by
  simp [test,«moses»,«isaiah»] at * <;> grind

end Talmud.ExileLossReturn
