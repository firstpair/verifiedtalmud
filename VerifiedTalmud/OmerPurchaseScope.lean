import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 66b:13. Rava limits Rabbi Akiva’s tithe obligation to the case where purchase funds covered only what was needed.
MODEL: Model the exemption from consecrated smoothing alone. Assume smoothing s and a purchase covering either the whole pile or only a required prefix n. Number units from one.
-/
namespace Talmud.OmerPurchaseScope
open Catalog

def test (v w : Person) (s f : Prop) (n x : Nat) := v=«rava» ∧ w=«rabbi-akiva» ∧ (s ∧ 0<x ∧ (f ∨ x≤n))

theorem criterion (s : Prop) (n x : Nat) :
    test «rava» «rabbi-akiva» s True n x ∧ ¬test «rava» «rabbi-akiva» s False n x ↔ s ∧ n<x := by
  simp [test,«rava»,«rabbi-akiva»] at * <;> grind

theorem boundary (n x k : Nat) (q : 0<x) :
    test «rava» «rabbi-akiva» True False (n+k) x ↔ x-n≤k := by
  simp [test,«rava»,«rabbi-akiva»] at * <;> omega

end Talmud.OmerPurchaseScope
