import VerifiedTalmud.GiftIntention

/-!
SOURCE: Jerusalem Talmud Shevuot 4:7:2. The Mishnah’s promised 200 is distinguished from a deposit. Yohanan permits withdrawal from a gift promise.
MODEL: Use the earlier sincerity test from Jerusalem Sheviit. Treat a revocable promise alone as supplying no enforceable debt.
-/
namespace Talmud.PromiseAndOath
open Catalog

open GiftIntention

def eligible (debt promise : Nat) (revocable : Bool) :=
  0 < debt + if revocable then 0 else promise

theorem counterexample (n : Nat) :
    meets «rabbi-yochanan-b-napacha» True False ∧ ¬eligible 0 n true := by
  simp [meets,eligible]

theorem distinction (d n : Nat) (s k : Prop)
    (h : meets «rabbi-yochanan-b-napacha» s k) :
    (s ∧ eligible d n false ∧ ¬eligible d n true) ↔ d=0 ∧ n>0 := by
  simp [meets,eligible] at *; grind

theorem promiseOnly :
    eligible 0 200 false ∧ ¬eligible 0 200 true := by simp [eligible]

end Talmud.PromiseAndOath
