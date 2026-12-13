import VerifiedTalmud.Catalog

namespace Talmud.SidonTreeInquiry
open Catalog

/- SOURCE: Avodah Zarah 48a:13–14.
MODELING: Restrict the dispute to the contested ashera category and read worship of the discovered image alone as excluding worship of the tree. -/

def sages (imageBelow : Prop) := imageBelow

def shimon (p : Person) (treeTarget : Prop) := p=«shimon-bar-yochai» ∧ treeTarget

def finding (imageBelow : Prop) (treeTarget : Prop) (figureOnly : Prop) := figureOnly → imageBelow ∧ ¬treeTarget

theorem whyInspectionMatters (imageBelow : Prop) (treeTarget : Prop) (figureOnly : Prop) : finding imageBelow treeTarget figureOnly → figureOnly → sages imageBelow ∧ ¬shimon «shimon-bar-yochai» treeTarget := by
  unfold sages shimon finding at *
  grind

theorem limitsOfDiscovery (imageBelow : Prop) (figureOnly : Prop) : imageBelow → ¬figureOnly → finding imageBelow True figureOnly ∧ finding imageBelow False figureOnly ∧ shimon «shimon-bar-yochai» True ∧ ¬shimon «shimon-bar-yochai» False := by
  unfold shimon finding at *
  grind

end Talmud.SidonTreeInquiry
