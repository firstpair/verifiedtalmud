import VerifiedTalmud.Catalog

namespace Talmud.KneadingObjection
open Catalog

/- SOURCE: Menachot 67a:8–10.
MODELING: Rava correlates exemption in smoothing and kneading. Test Pappa's mixed case before further replies. The counterexample targets the nonexemption direction. -/

def kneadingObjection (p : Person) (grain : Prop) (dough : Prop) := p=rava ∧ ((grain → dough) ∧ (¬grain → ¬dough))

theorem criterion (grain : Prop) (dough : Prop) : ¬kneadingObjection rava grain dough ∧ (grain → dough) ↔ ¬grain ∧ dough := by
  unfold kneadingObjection at *
  grind

theorem consequence (grain : Prop) (dough : Prop) : ¬kneadingObjection rava grain dough ↔ (grain ∧ ¬dough) ∨ (¬grain ∧ dough) := by
  unfold kneadingObjection at *
  grind

end Talmud.KneadingObjection
