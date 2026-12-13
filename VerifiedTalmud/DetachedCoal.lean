import VerifiedTalmud.Catalog

namespace Talmud.DetachedCoal
open Catalog

/- SOURCE: Yoma 46b:5–7.
MODELING: In the reconciled account of extinguishing a coal, Rava limits severance to removal for the designated purpose. Test only the distinctions in this discussion. -/

def detachedCoal (p : Person) (altar : Prop) (moved : Prop) (purpose : Prop) :=
 (p=abaye ∧ (altar ∨ moved)) ∨ (p=rava ∧ (altar ∨ (moved ∧ ¬purpose)))

theorem contrast (altar : Prop) (moved : Prop) (purpose : Prop) : detachedCoal abaye altar moved purpose ∧ ¬detachedCoal rava altar moved purpose ↔ ¬altar ∧ moved ∧ purpose := by
  have ne : abaye ≠ rava := by decide
  unfold detachedCoal; grind

theorem intersection (altar : Prop) (moved : Prop) (purpose : Prop) : moved ∧ ¬purpose → detachedCoal abaye altar moved purpose ∧ detachedCoal rava altar moved purpose := by
  have ne : abaye ≠ rava := by decide
  unfold detachedCoal; grind

end Talmud.DetachedCoal
