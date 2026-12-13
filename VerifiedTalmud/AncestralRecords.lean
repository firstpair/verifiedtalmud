import VerifiedTalmud.Catalog

namespace Talmud.AncestralRecords
open Catalog

/- SOURCE: Kiddushin 76a:7–9.
MODELING: Abstract an otherwise required check with a common prior exemption. Keep the two additional credentials separate. An authority’s positive illustration is not taken as rejection of other exemptions. -/

def excused (p : Person) (prior signed listed : Prop) :=
  prior ∨ (p = «rabbi-yose-b-chalafta» ∧ signed) ∨
    (p = «rabbi-hanina-b-antigonos» ∧ listed)

theorem separation (a b c : Prop) :
    (excused «rabbi-yose-b-chalafta» a b c ∧ ¬excused «rabbi-hanina-b-antigonos» a b c)
      ↔ ¬a ∧ b ∧ ¬c := by
  have ne : «rabbi-yose-b-chalafta» ≠ «rabbi-hanina-b-antigonos» := by decide
  unfold excused
  grind

theorem agreement (a b c : Prop) :
    (excused «rabbi-yose-b-chalafta» a b c ↔ excused «rabbi-hanina-b-antigonos» a b c)
      ↔ a ∨ (b ↔ c) := by
  have ne : «rabbi-yose-b-chalafta» ≠ «rabbi-hanina-b-antigonos» := by decide
  unfold excused
  grind

theorem joint (a b c : Prop) :
    (¬excused «rabbi-yose-b-chalafta» a b c ∧ ¬excused «rabbi-hanina-b-antigonos» a b c)
      ↔ ¬a ∧ ¬b ∧ ¬c := by
  unfold excused
  grind

end Talmud.AncestralRecords
