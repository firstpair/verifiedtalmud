import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ImmersionTension
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:1:7.
MODELING: Mana answers a contrast between two immersion rulings by distinguishing loose and tight fittings. Test a uniform dependence on looseness against the reports. -/

def reports (firstPermitted : Prop) (secondPermitted : Prop) := firstPermitted ∧ ¬secondPermitted

def uniform (firstLoose : Prop) (secondLoose : Prop) (firstPermitted : Prop) (secondPermitted : Prop) := (firstPermitted ↔ firstLoose) ∧ (secondPermitted ↔ secondLoose)

def attribution7 : List String := ["וּמַזִּין", "עֲלֵיהֶן", "וְטוֹבְלִין", "בִּמְקוֹמָן.", "תַּמָּן", "תַּנִּינָן.", "לֹא", "תִטְבֹּל", "בָּהֶן", "עַד", "שֶׁתְּרַפֵּם.", "וְכָא", "הוּא", "אָמַר", "הָכֵין.", "אָמַר", "רִבִּי", "מָנָא.", "כָּאן", "בְּרָפִים.", "כָּאן", "בָּאֲפוּצִים."]

def participant (p : Person) : Bool :=
  if p = «mana-animal-immersion» then decide ((attribution7.drop 16).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem reconstruction (firstLoose : Prop) (secondLoose : Prop) (firstPermitted : Prop) (secondPermitted : Prop) : (participant «mana-animal-immersion» = true) ∧
    (uniform firstLoose secondLoose firstPermitted secondPermitted → (reports firstPermitted secondPermitted ↔ firstLoose ∧ ¬secondLoose)) := by
  refine ⟨by decide, ?_⟩
  unfold reports uniform at *
  grind

theorem uniformityCost (firstLoose : Prop) (secondLoose : Prop) (firstPermitted : Prop) (secondPermitted : Prop) : (participant «mana-animal-immersion» = true) ∧
    (reports firstPermitted secondPermitted → (firstLoose ↔ secondLoose) → ((firstPermitted ↔ firstLoose) ↔ ¬(secondPermitted ↔ secondLoose))) := by
  refine ⟨by decide, ?_⟩
  unfold reports at *
  grind

end Talmud.ImmersionTension
