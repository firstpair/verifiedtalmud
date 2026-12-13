import VerifiedTalmud.Catalog

namespace Talmud.SilenceOfRival
open Catalog

/- SOURCE: Yevamot 118a:1–3.
MODELING: Compare the explicit denial case with the proposed inference from silence. Assume that a rival's word by itself cannot supply sufficient evidence, and no other testimony is present. -/

def explicit (denies : Prop) (permits : Prop) := denies → ¬permits

def limitRule (silent : Prop) (permits : Prop) := silent → ¬permits

def inference (silent : Prop) (permits : Prop) := silent → permits

theorem noConverseBySilence (denies : Prop) (silent : Prop) (permits : Prop) : silent → ¬permits → explicit denies permits ∧ limitRule silent permits ∧ ¬inference silent permits := by
  unfold explicit limitRule inference at *
  grind

theorem exhaustingResponses (denies : Prop) (silent : Prop) (permits : Prop) : explicit denies permits → limitRule silent permits → denies ∨ silent → ¬permits := by
  unfold explicit limitRule at *
  grind

end Talmud.SilenceOfRival
