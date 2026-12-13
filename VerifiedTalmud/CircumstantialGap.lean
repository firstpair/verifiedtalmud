import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 4:9:1-2. Shimon ben Shetaḥ distinguishes personal conviction from the testimony he can give about an act he did not see.
MODEL: Separate observation of the decisive event from observations before and after. Test only the direct observation condition.
-/
namespace Talmud.CircumstantialGap
open Catalog

def test (v : Person) (before act after : Prop) := v=«shimon-b-shetach» ∧ before ∧ after ∧ ¬act

theorem ambiguity :
    ¬∃ infer : Prop → Prop → Prop, ∀ b a c, (infer b c ↔ test «shimon-b-shetach» b a c) := by
  rintro ⟨f,h⟩; have x:=h True False True; have y:=h True True True; simp [test] at x y; contradiction

theorem pool (p q r t : Prop) (h : test «shimon-b-shetach» p False q) :
    test «shimon-b-shetach» (p ∨ r) False (q ∨ t) ∧ ¬test «shimon-b-shetach» (p ∨ r) True (q ∨ t) := by
  simp [test] at * <;> grind

end Talmud.CircumstantialGap
