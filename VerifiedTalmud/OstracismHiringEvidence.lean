import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 15b:3-4. Rav Yosef’s proposed work analogy is tested against explicit permission to be hired.
MODEL: Treat the proposed reading as requiring a daytime bar and the narrower reading as silent on work. Assume hiring authorizes work during the disputed period, as in the inference. The final evidence is anonymous.
-/
namespace Talmud.OstracismHiringEvidence
open Catalog

def test (v : Person) (b h p : Prop) := v=«rav-yosef-b-chiyya» ∧ ((b → ¬p) ∧ (h → p))

theorem criterion (b p : Prop) :
    test «rav-yosef-b-chiyya» b True p ↔ ¬b ∧ p := by
  simp [test] at * <;> grind

theorem boundary (b h : Prop) :
    test «rav-yosef-b-chiyya» b h True ∧ test «rav-yosef-b-chiyya» b h False ↔ ¬b ∧ ¬h := by
  simp [test] at * <;> grind

end Talmud.OstracismHiringEvidence
