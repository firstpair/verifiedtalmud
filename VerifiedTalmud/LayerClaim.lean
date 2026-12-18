import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LayerClaim
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 9:1:10.
MODELING: Samuel bar Isaac’s concern about false attribution to layers. Assume a recognizable forbidden source defeats the cover story, without assuming the converse. -/

def screen (p : Person) (recognizable : Prop) (forbidden : Prop) (layerClaim : Prop) (credible : Prop) := p=«rabbi-shmuel-b-yitzhak» ∧ (recognizable → forbidden → layerClaim → ¬credible)

def attribution10 : List String := ["שֶׁאֵין", "כְּיוֹצֵא", "בָהֶן", "בְּיַרְקוֹת", "הַשָּׂדֶה.", "וּמִפְּנֵי", "שֶׁאֵין", "כְּיוֹצֵא", "בָהֶן", "בְּיַרְקוֹת", "הַשָּׂדֶה", "יְהוּ", "אֲסוּרִין.", "רִבִּי", "חָמָא", "בַּר", "עוּקְבָּא", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָא", "מִפְנֵי", "שֶׁדַּרְכָּן", "לְגַדֵּל", "אִמָּהוֹת.", "וּמִפְנֵי", "שֶׁדַּרְכָּן", "לְגַדֵּל", "אִמָּהוֹת", "יְהוּ", "אֲסוּרִין.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "כָּל", "הַיֶּרֶק", "אַתְּ", "יָכוֹל", "לַעֲמוֹד", "עָלָיו", "אִם", "חָדָשׁ", "הוּא", "אִם", "יָשָׁן", "הוּא", "בְּרַם", "הָכָא", "שֶׁלֹּא", "יֵלֵךְ", "וְיָבִיא", "מִן", "הָאִיסּוּר", "וְיֹאמַר", "מִן", "הָאִמָּהוֹת", "הֵבֵאתִי."]

def participant (p : Person) : Bool :=
  if p = «rebbi-hamai-b-uqba» then decide ((attribution10.drop 13).take 4 = ["רִבִּי", "חָמָא", "בַּר", "עוּקְבָּא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((attribution10.drop 18).take 4 = ["רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָא"]) else
  false

theorem concealmentCondition (recognizable : Prop) (forbidden : Prop) (layerClaim : Prop) (credible : Prop) : (participant «rebbi-hamai-b-uqba» = true ∧
     participant «rabbi-yose-b-chanina» = true) ∧
    (screen «rabbi-shmuel-b-yitzhak» recognizable forbidden layerClaim credible → forbidden → layerClaim → credible → ¬recognizable) := by
  refine ⟨by decide, ?_⟩
  unfold screen at *
  grind

theorem noGuaranteedDeception  : (participant «rebbi-hamai-b-uqba» = true ∧
     participant «rabbi-yose-b-chanina» = true) ∧
    (screen «rabbi-shmuel-b-yitzhak» False True True True ∧ screen «rabbi-shmuel-b-yitzhak» False True True False) := by
  refine ⟨by decide, ?_⟩
  unfold screen at *
  grind

end Talmud.LayerClaim
