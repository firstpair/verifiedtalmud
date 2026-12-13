import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 28b:23-24. Shmuel HaKatan composes the blessing requested by Rabban Gamliel yet forgets it the following year.
MODEL: Test a proposed inference from composition to lasting recall. Treat successful composition as initial knowledge.
-/
namespace Talmud.BlessingForgetting
open Catalog

def test (v w : Person) (c i r : Prop) := v=«shmuel-the-little» ∧ w=«rabban-gamliel» ∧ (c → i) ∧ (i → r)

theorem criterion (c i : Prop) (h : c) :
    ¬test «shmuel-the-little» «rabban-gamliel» c i False := by
  simp [test,«shmuel-the-little»,«rabban-gamliel»] at * <;> grind

theorem boundary (i r : Prop) :
    test «shmuel-the-little» «rabban-gamliel» True i r ↔ i ∧ r := by
  simp [test,«shmuel-the-little»,«rabban-gamliel»] at * <;> grind

end Talmud.BlessingForgetting
