import VerifiedTalmud.Catalog
/-! 15a:2–3. OBJECTION The quoted distinction limits the precedent for anointing. Treat original and later vessels separately. -/
namespace Talmud.MosesVessels
open Catalog

def initiated (p : Person) (original oil service : Bool) :=
  p = «moses» ∧ (if original then oil else service) = true

theorem distinguish (a s : Bool) :
    (initiated «moses» true a s ↔ initiated «moses» false a s) ↔ a = s := by
  cases a <;> cases s <;> simp [initiated]

theorem counterexamples : (initiated «moses» true true false ∧ ¬ initiated «moses» false true false) ∧
    (initiated «moses» false false true ∧ ¬ initiated «moses» true false true) := by
  unfold initiated; decide

end Talmud.MosesVessels
