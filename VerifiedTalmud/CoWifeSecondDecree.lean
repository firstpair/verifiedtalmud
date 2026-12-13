import VerifiedTalmud.Catalog

namespace Talmud.CoWifeSecondDecree
open Catalog

/- SOURCE: Yevamot 109a:11–12.
MODELING: Target denotes the woman subject to the original restriction as opposed to the rival wife. Model a single chosen procedure. Compare release alone with the alternative reading offered to defend Rav Nahman. -/

def strict (release : Prop) (union : Prop) := release ∧ ¬union

def limited (p : Person) (target : Prop) (release : Prop) (union : Prop) := p=«rav-nachman-b-yaakov» ∧ ¬(release ↔ union) ∧ (target → release)

theorem exactExtension (target : Prop) (release : Prop) (union : Prop) : limited «rav-nachman-b-yaakov» target release union ∧ ¬strict release union ↔ ¬target ∧ union ∧ ¬release := by
  unfold strict limited at *
  grind

theorem sharedRestriction (target : Prop) (release : Prop) (union : Prop) : target → (limited «rav-nachman-b-yaakov» target release union ↔ strict release union) := by
  unfold strict limited at *
  grind

end Talmud.CoWifeSecondDecree
