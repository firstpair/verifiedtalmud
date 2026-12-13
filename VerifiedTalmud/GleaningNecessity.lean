import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 134b:3-5. Rav Sheshet releases gleanings in the absence of recipients. The objection distinguishes teruma.
MODEL: Count lots requiring provision, with teruma always separated and gleanings counted only where poor recipients are present.
-/
namespace Talmud.GleaningNecessity
open Catalog

def test (v : Person) (t g poor due : Nat) := v=«rav-sheshet» ∧ due=t+(if poor=0 then 0 else g)

theorem criterion (t g p d : Nat) (h : test «rav-sheshet» t g p d) :
    d<t+g ↔ p=0 ∧ g>0 := by
  simp [test] at * <;> grind

theorem boundary (t g p d : Nat) (h : test «rav-sheshet» t g p d) :
    test «rav-sheshet» t g (p+1) d ↔ p>0 ∨ g=0 := by
  simp [test] at * <;> grind

end Talmud.GleaningNecessity
