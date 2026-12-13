import VerifiedTalmud.Catalog

namespace Talmud.AnnouncementCases
open Catalog

/- SOURCE: Chullin 94b:7–8.
MODELING: Distinguish local custom from an actual announcement that day. Model the first and last clauses together. A place lacking the custom has no scheduled announcement. -/

def account (p : Person) (middle custom announced : Prop) := (p=abaye ∧ (custom ↔ middle) ∧ (announced → custom)) ∨ (p=rava ∧ custom ∧ (announced ↔ ¬middle))

theorem agree (m c a : Prop) : account abaye m c a ∧ account rava m c a ↔ m ∧ c ∧ ¬a := by
  have ne : abaye ≠ rava := by decide
  unfold account; grind

theorem change (c a b : Prop) : ¬(account abaye False c a ∧ account abaye True c b) := by
  have ne : abaye ≠ rava := by decide
  unfold account; grind

end Talmud.AnnouncementCases
