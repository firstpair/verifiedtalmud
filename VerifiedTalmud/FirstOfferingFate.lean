import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FirstOfferingFate
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 3:2:16.
MODELING: For a surviving first offering distinguish Yohanan’s displacement from Zeira’s narrower condition for immediate disposition. No claim of final law. -/

def setAside (p : Person) (present : Prop) := p=«rabbi-yochanan-b-napacha» ∧ present

def immediate (p : Person) (present : Prop) (animalFit : Prop) (bloodFit : Prop) := p=«rav-zera» ∧ present ∧ ¬animalFit ∧ ¬bloodFit

def attribution16 : List String := ["מוֹדֶה", "רִבִּי", "יוֹחָנָן", "שֶׁאִם", "הָיְתָה", "רִאשׁוֹנָה", "קַיֶימֶת", "שֶׁהִיא", "נִדְחֵית.", "מַה", "יֵעָשֶׂה", "בָהּ.", "רִבִּי", "יָסָא", "אָמַר.", "תְּלוּיָה", "בְכַפָּרָה.", "אָמַר", "רִבִּי", "זְעִירָא.", "כָּל", "שֶׁלֹּא", "נִרְאֵית", "לֹא", "הִיא", "וְלֹא", "דָמֶיהָ", "מֵתָה", "מִיָּד."]

def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((attribution16.drop 12).take 2 = ["רִבִּי", "יָסָא"]) else
  false

theorem remainingQuestion (present : Prop) (animalFit : Prop) (bloodFit : Prop) : (participant «rabbi-assi» = true) ∧
    (setAside «rabbi-yochanan-b-napacha» present → (¬immediate «rav-zera» present animalFit bloodFit ↔ animalFit ∨ bloodFit)) := by
  refine ⟨by decide, ?_⟩
  unfold setAside immediate at *
  grind

theorem oneRouteEnough (present : Prop) (bloodFit : Prop) : (participant «rabbi-assi» = true) ∧
    (present → bloodFit → setAside «rabbi-yochanan-b-napacha» present ∧ ¬immediate «rav-zera» present False bloodFit) := by
  refine ⟨by decide, ?_⟩
  unfold setAside immediate at *
  grind

end Talmud.FirstOfferingFate
