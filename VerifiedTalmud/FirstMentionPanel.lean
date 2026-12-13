import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 1:1:3. Yoshiah counts three mentions. Yonatan omits the introductory one and adds a judge to avoid a tie.
MODEL: Compare the two derivations for a hypothetical total of at least two mentions. Only Yonatan’s derivation applies an explicit parity correction.
-/
namespace Talmud.FirstMentionPanel
open Catalog

def test (v : Person) (mentions seats : Nat) := v=«rabbi-yoshiah» ∧ seats=mentions ∨ v=«rabbi-yonatan» ∧ seats=mentions-1+(if (mentions-1)%2=0 then 1 else 0)

theorem criterion (m s : Nat) (_h : 2≤m) (_k : test «rabbi-yoshiah» m s) :
    test «rabbi-yonatan» m s ↔ m%2=1 := by
  simp [test,«rabbi-yoshiah»,«rabbi-yonatan»] at * <;> grind

theorem boundary (m s : Nat) (_h : 2≤m) (_k : test «rabbi-yonatan» m s) :
    s%2=1 ∧ s≤m ∧ m≤s+1 := by
  simp [test,«rabbi-yoshiah»,«rabbi-yonatan»] at * <;> grind

end Talmud.FirstMentionPanel
