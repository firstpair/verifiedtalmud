import VerifiedTalmud.Catalog

namespace Talmud.GrainRestitution
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 2:1:3.
MODELING: Model Rav's good-grain obligation. Yose's inference against remixing requires the premise that permission to restore the impurities would remove the duty to supply good grain. -/

def charge (p : Person) (removed : Prop) (good : Prop) := p=rav ∧ (removed → good)

def bridge (good : Prop) (restore : Prop) := restore → ¬good

theorem proofOfExclusion (removed : Prop) (good : Prop) (restore : Prop) : charge rav removed good → bridge good restore → removed → ¬restore := by
  unfold charge bridge at *
  grind

theorem missingImplication (removed : Prop) (good : Prop) (restore : Prop) : removed → good → charge rav removed good ∧ (¬bridge good restore ↔ restore) := by
  unfold charge bridge at *
  grind

end Talmud.GrainRestitution
