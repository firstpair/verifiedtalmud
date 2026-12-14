import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 85b:2-4. Rabbi Ammi’s pearl decision and Rav Nahman’s goblet decision rely on the same two grounds subject to access.
MODEL: Model the stated evidentiary route through insufficient wealth, a distinctive sign and no regular access, not all possible proof.
-/
namespace Talmud.DepositorAccessAnalogy
open Catalog

def test (v : Person) (i s a : Prop) := (v=«rabbi-ammi» ∨ v=«rav-nachman-b-yaakov») ∧ i ∧ s ∧ ¬a

theorem criterion (i s a : Prop) (h : test «rabbi-ammi» i s a) :
    test «rav-nachman-b-yaakov» i s a ∧ ¬test «rav-nachman-b-yaakov» i s (¬a) := by
  simp [test,«rabbi-ammi»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (i s a b : Prop) :
    test «rabbi-ammi» i s a ∧ ¬test «rav-nachman-b-yaakov» i s b ↔ i ∧ s ∧ ¬a ∧ b := by
  simp [test,«rabbi-ammi»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.DepositorAccessAnalogy
