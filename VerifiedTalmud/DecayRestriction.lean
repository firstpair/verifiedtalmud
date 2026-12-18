import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DecayRestriction
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 4:1:4.
MODELING: Yose bar Hanina qualifies the stated materials. Decayed denotes substantial decomposition only. -/

def qualified (p : Person) (material : Prop) (decayed : Prop) := p=«rabbi-yose-b-chanina» ∧ material ∧ ¬decayed

def attribution4 : List String := ["אַבִּין", "בָעֵי.", "בָּלְלָן", "מָה", "הֵן.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "טוֹמְנִין", "בַּכְּסוּת", "וּבַפֵּירוֹת", "וּבְכַנְפֵי", "יוֹנָה.", "רִבִּי", "יוֹסֵה", "בֶּן", "פָּזִי", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה.", "הָדָא", "דְתֵימַר", "בּשֶׁלֹּא", "רָבַת", "רַקָבוֹבִיתָן.", "אֲבָל", "אִם", "רָבַת", "רַקָבוֹבִיתָן", "אָסוּר", "לִטְמוֹן", "בָּהֶן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-avin-unspecified» then decide ((attribution4.drop 0).take 2 = ["אַבִּין", "בָעֵי."]) else
  if p = «rebbi-yose-b-pazi» then decide ((attribution4.drop 13).take 4 = ["רִבִּי", "יוֹסֵה", "בֶּן", "פָּזִי"]) else
  false

theorem difference (material : Prop) (decayed : Prop) : (participant «rabbi-avin-unspecified» = true ∧
     participant «rebbi-yose-b-pazi» = true) ∧
    (material ∧ ¬qualified «rabbi-yose-b-chanina» material decayed ↔ material ∧ decayed) := by
  refine ⟨by decide, ?_⟩
  unfold qualified at *
  grind

theorem noImprovement (material : Prop) : (participant «rabbi-avin-unspecified» = true ∧
     participant «rebbi-yose-b-pazi» = true) ∧
    (¬qualified «rabbi-yose-b-chanina» material True ∧ (qualified «rabbi-yose-b-chanina» material False ↔ material)) := by
  refine ⟨by decide, ?_⟩
  unfold qualified at *
  grind

end Talmud.DecayRestriction
