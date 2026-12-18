import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.UnusableFirst
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 3:2:9.
MODELING: Zeira’s reported sufficient condition for immediate disposition contrasts with Yose’s deferred treatment. Read Hebrew damim as monetary value, English has blood. -/

def ground (p : Person) (usable : Prop) (valueUsable : Prop) (immediate : Prop) := p=«rav-zera» ∧ (¬usable ∧ ¬valueUsable → immediate)

def deferral (immediate : Prop) := ¬immediate

def attribution9 : List String := ["הַכֹּל", "מוֹדִין", "שֶׁאִם", "הָיְתָה", "רִאשׁוֹנָה", "קַיֶימֶת", "שֶׁהִיא", "נִדְחֵית.", "מַה", "יֵעָשֶׂה", "בָהּ.", "רִבִּי", "יוֹסֵי", "אָמַר.", "תְּלוּיָה", "בְכַפָּרָה.", "אָמַר", "רִבִּי", "זְעִירָא.", "כָּל", "שֶׁלֹּא", "נִרְאִית", "לֹא", "הִיא", "וְלֹא", "דָמֶיהָ", "מֵתָה", "מִיָּד."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution9.drop 11).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem compatibility (usable : Prop) (valueUsable : Prop) (immediate : Prop) : (participant «rabbi-yose-b-zevida» = true) ∧
    (ground «rav-zera» usable valueUsable immediate → deferral immediate → usable ∨ valueUsable) := by
  refine ⟨by decide, ?_⟩
  unfold ground deferral at *
  grind

theorem noConverse  : (participant «rabbi-yose-b-zevida» = true) ∧
    (ground «rav-zera» False True True ∧ ground «rav-zera» False True False) := by
  refine ⟨by decide, ?_⟩
  unfold ground at *
  grind

end Talmud.UnusableFirst
