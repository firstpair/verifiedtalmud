import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ReconsideredScope
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 1:2:4.
MODELING: Jonah limits the case to betrothal. Compare Yose's initial broader response with his reported change. The two stages are treated as alternatives. -/

def limited (p : Person) (betrothed : Prop) := p=«rabbi-yonah» ∧ betrothed

def initial (betrothed : Prop) (married : Prop) := betrothed ∨ married

def attribution4 : List String := ["רִבִּי", "יוֹנָה", "אָמַר.", "בִּלְבַד", "מִן", "הָאֵירוּסִין.", "רִבִּי", "יוֹסֵה", "אָמַר.", "אַף", "מִן", "הַנִּישּׂוּאִין.", "בְּמַחֲזֵירָה", "תִנְיָנָא", "חָזַר", "בּוֹ", "רִבִּי", "יוֹסֵי.", "אָמַר", "לֵיהּ", "רִבִּי", "פִּינְחָס.", "לֹא", "כֵן", "אִלְּפָן", "רִבִּי.", "מִן", "הַנִּישּׂוּאִין.", "אָמַר", "לֵיהּ.", "וְהִיא", "קְבוּעָה", "גַּבָּךְ", "כְּמַסְמֵרָא."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution4.drop 6).take 2 = ["רִבִּי", "יוֹסֵה"]) else
  if p = «rabbi-pinchas» then decide ((attribution4.drop 20).take 2 = ["רִבִּי", "פִּינְחָס."]) else
  false

theorem lostApplication (betrothed : Prop) (married : Prop) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-pinchas» = true) ∧
    (initial betrothed married ∧ ¬limited «rabbi-yonah» betrothed ↔ married ∧ ¬betrothed) := by
  refine ⟨by decide, ?_⟩
  unfold limited initial at *
  grind

theorem inconclusiveEvidence (betrothed : Prop) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-pinchas» = true) ∧
    (betrothed → limited «rabbi-yonah» betrothed ∧ initial betrothed False ∧ initial betrothed True) := by
  refine ⟨by decide, ?_⟩
  unfold limited initial at *
  grind

end Talmud.ReconsideredScope
