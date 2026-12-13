import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 38a:16. The account of Moses distinguishes reasoning from a lesser case from acting without permission.
MODEL: On this paragraph alone the inference is a proposed transfer from helpers to principals, without presuming the transfer valid against an explicit contrary directive. No subsequent narrative conclusion is assumed.
-/
namespace Talmud.MosesInferenceLimit
open Catalog

def test (v : Person) (h p d : Prop) := v=«moses» ∧ (h ∧ (h → p) ∧ (d → ¬p))

theorem criterion (h d : Prop) :
    (test «moses» h True d ∨ test «moses» h False d) ↔ h ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (h p : Prop) (q : test «moses» h p False) :
    ¬test «moses» h (¬p) True ∧ ¬test «moses» h p True := by
  simp [test] at * <;> grind

end Talmud.MosesInferenceLimit
