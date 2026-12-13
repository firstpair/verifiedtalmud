import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 4:8:13. Yose distinguishes collecting the full loan entry from half a doubled entry.
MODEL: Express face amounts in even units to avoid rounding. Compare customs even with different nominal entries.
-/
namespace Talmud.DoubledKetubahRecovery
open Catalog

def test (v : Person) (doubled : Prop) (halfFace paid : Nat) := v=«rabbi-yose-b-chalafta» ∧ ((doubled ∧ paid=halfFace) ∨ (¬doubled ∧ paid=2*halfFace))

theorem criterion (a b p : Nat) (_h : test «rabbi-yose-b-chalafta» False a p) :
    test «rabbi-yose-b-chalafta» True b p ↔ b=2*a := by
  simp [test] at * <;> grind

theorem boundary (a p q : Nat) (_h : test «rabbi-yose-b-chalafta» False a p) (_k : test «rabbi-yose-b-chalafta» True a q) :
    p-q=a ∧ (p=q ↔ a=0) := by
  simp [test] at * <;> grind

end Talmud.DoubledKetubahRecovery
