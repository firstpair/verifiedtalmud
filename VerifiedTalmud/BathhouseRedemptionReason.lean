import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 1:4:2-4. Ḥalafta ben Shaul permits demai redemption in a bathhouse because no blessing is required. The contrast is with certain produce.
MODEL: Use the blessing obstacle alone and combine the separate setting restrictions on bathhouse and undress. No broader permission follows.
-/
namespace Talmud.BathhouseRedemptionReason
open Catalog

def test (v : Person) (certain bath undressed : Prop) := v=«rebbi-halaphta-b-shal» ∧ (¬certain ∨ ¬bath ∧ ¬undressed)

theorem criterion (b u : Prop) :
    test «rebbi-halaphta-b-shal» False b u ∧ ¬test «rebbi-halaphta-b-shal» True b u ↔ b ∨ u := by
  simp [test] at * <;> grind

theorem boundary (c u : Prop) :
    test «rebbi-halaphta-b-shal» c False u ∧ ¬test «rebbi-halaphta-b-shal» c True u ↔ c ∧ ¬u := by
  simp [test] at * <;> grind

end Talmud.BathhouseRedemptionReason
