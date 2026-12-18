import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.VegetableTrimmingCase
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 11:4:5.
MODELING: Use Abbahu's report of Yohanan on vegetable trimmings. Compare Dosa's permission and the restricted opposition. Leave Abun's question open. -/

def dosa (p : Person) (permit : Prop) := p=«rabbi-dosa» ∧ permit

def others (p : Person) (gardener : Prop) (permit : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (permit ↔ ¬gardener)

def attribution5 : List String := ["תַּמָּן", "תַּנִּינָן", "מֵעֵי", "אֲבַטִּיחַ", "וּקְנִובַת", "יָרָק", "שֶׁל", "תְּרוּמָה.", "רִבִּי", "דוֹסָא", "מַתִּיר", "לְזָרִים", "וַחֲכָמִים", "אוֹסְרִין.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "לֹא", "שָׁנוּ", "אֶלָּא", "בִקְנִובַת", "יָרָק", "שֶׁל", "גַּנָּנִין.", "אֲבָל", "בִּקְנִובַת", "יָרָק", "שֶׁל", "בַּעֲלֵי", "בָתִּים", "אַף", "רַבָּנִין", "מוֹדִיין.", "רִבִּי", "בּוּן", "בָּעַיִין.", "לֹא", "מִסְתַּבְּרָא", "בִּתְרוּמָה", "גְדוֹלָה", "אֲבָל", "בִּתרוּמַת", "מַעֲשֵׂר", "אֵין", "הֶעָלִין", "תְּלוּשִׁין", "עַל", "הֶעָלִין", "וְלֹא", "הַקְּלָחִים", "תְּלוּשִׁין", "עַל", "הַקְּלָחִין."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution5.drop 14).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-abun-jerusalem» then decide ((attribution5.drop 35).take 2 = ["רִבִּי", "בּוּן"]) else
  false

theorem commonPermission (gardener : Prop) (permit : Prop) : (participant «rabbi-abahu» = true ∧
     participant «rabbi-abun-jerusalem» = true) ∧
    (dosa «rabbi-dosa» permit ∧ others «rabbi-yochanan-b-napacha» gardener permit ↔ permit ∧ ¬gardener) := by
  refine ⟨by decide, ?_⟩
  unfold dosa others at *
  grind

theorem professionalSource (gardener : Prop) (permit : Prop) : (participant «rabbi-abahu» = true ∧
     participant «rabbi-abun-jerusalem» = true) ∧
    (¬(dosa «rabbi-dosa» permit ↔ others «rabbi-yochanan-b-napacha» gardener permit) ↔ gardener) := by
  refine ⟨by decide, ?_⟩
  unfold dosa others at *
  grind

end Talmud.VegetableTrimmingCase
