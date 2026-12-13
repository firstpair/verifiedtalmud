import VerifiedTalmud.Catalog
/-! 73b:8. The limits Rava places on his approval of the conduct narrated about Seoram. A description of this argument only. -/
namespace Talmud.SeoramDistinction
open Catalog

def citedGround (actor reviewer : Person) (observed improper : Prop) :=
  actor = «rav-seoram» ∧ reviewer = «rava» ∧ observed ∧ improper

theorem exclusion (o : Prop) : ¬ citedGround «rav-seoram» «rava» o False := by
  simp [citedGround]

theorem necessary (o i : Prop) : ¬ citedGround «rav-seoram» «rava» o i ↔ ¬ o ∨ ¬ i := by
  simp [citedGround]
  grind

end Talmud.SeoramDistinction
