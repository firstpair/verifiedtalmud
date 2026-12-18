import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AnimalExtension
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:1:5.
MODELING: Model Zeira’s parallel forward transfer to a fixed other animal. Assume exclusive and exhaustive base status only where specified. -/

def parallel (p : Person) (basePermit : Prop) (baseBan : Prop) (otherPermit : Prop) (otherBan : Prop) := p=«rav-zera» ∧ (basePermit → otherPermit) ∧ (baseBan → otherBan)

def attribution5 : List String := ["רִבִּי", "שְׁמוּאֵל", "בְשֵׁם", "רִבִּי", "זְעִירָא.", "כְּמַה", "דְתֵימַר", "לְעִנְיָין", "אִיסּוּר.", "וְכֵן", "כָּל", "שְׁאָר", "הַבְּהֵמָה.", "לְעִנְיָין", "הֵיתֵר", "וְכֵן."]

def participant (p : Person) : Bool :=
  if p = «rebbi-samuel» then decide ((attribution5.drop 0).take 2 = ["רִבִּי", "שְׁמוּאֵל"]) else
  false

theorem banOnlyGap (basePermit : Prop) (baseBan : Prop) (otherPermit : Prop) (otherBan : Prop) : (participant «rebbi-samuel» = true) ∧
    ((baseBan → otherBan) → (¬parallel «rav-zera» basePermit baseBan otherPermit otherBan ↔ basePermit ∧ ¬otherPermit)) := by
  refine ⟨by decide, ?_⟩
  unfold parallel at *
  grind

theorem exclusiveStatus (basePermit : Prop) (baseBan : Prop) (otherPermit : Prop) (otherBan : Prop) : (participant «rebbi-samuel» = true) ∧
    ((baseBan ↔ ¬basePermit) → (otherBan ↔ ¬otherPermit) → (parallel «rav-zera» basePermit baseBan otherPermit otherBan ↔ (basePermit ↔ otherPermit))) := by
  refine ⟨by decide, ?_⟩
  unfold parallel at *
  grind

end Talmud.AnimalExtension
