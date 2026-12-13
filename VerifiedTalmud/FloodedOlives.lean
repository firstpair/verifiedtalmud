import VerifiedTalmud.Catalog
/-! 101a:2–6. DISPUTE compare the first and corrected reports in the clod case. MODELING half units of fruit for the owner of the trees. -/
namespace Talmud.FloodedOlives
open Catalog

def treeShare (reporter : Person) (within : Prop) [Decidable within] :=
  if reporter = «ulla» then (if within then 2 else 1) else (if within then 1 else 0)

theorem shift (w : Prop) [Decidable w] : treeShare «ulla» w = treeShare «ravin» w + 1 := by
  have h : «ravin» ≠ «ulla» := by decide
  by_cases e : w <;> simp [treeShare,h,e]

theorem half (w : Prop) [Decidable w] :
    (treeShare «ulla» w = 1 ↔ ¬ w) ∧ (treeShare «ravin» w = 1 ↔ w) := by
  have h : «ravin» ≠ «ulla» := by decide
  by_cases e : w <;> simp [treeShare,h,e]

theorem recovery (p : Person) : treeShare p True = treeShare p False + 1 := by
  by_cases e : p = «ulla» <;> simp [treeShare,e]

end Talmud.FloodedOlives
