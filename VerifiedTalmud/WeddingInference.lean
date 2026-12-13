import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 9a:3. Aha ben Hanina's report in 9a:2 and Yitzhak bar Yosef's account of an inference in 9a:3–4.
MODEL: Test sufficiency of evidence about a post-dawn evening Shema, holding the time before sunrise fixed. The broad reading is a hypothesis.
-/
namespace Talmud.WeddingInference
open Catalog

def supports (report : Person) (pressure : Prop) :=
  report = «rabbi-aha-b-rabbi-hanina» ∨ pressure

theorem agreement (p : Prop) :
    (supports «rabbi-aha-b-rabbi-hanina» p ↔ supports «rav-yitzhak-b-yosef» p) ↔ p := by
  simp [supports, «rabbi-aha-b-rabbi-hanina», «rav-yitzhak-b-yosef»]

theorem witness :
    ¬ ∀ v, supports v True → ∀ p, supports v p := by
  intro h
  have e := h «rav-yitzhak-b-yosef» (Or.inr trivial) False
  simp [supports, «rabbi-aha-b-rabbi-hanina», «rav-yitzhak-b-yosef»] at e

end Talmud.WeddingInference
