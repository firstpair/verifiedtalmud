import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BoundaryAndDedication
open Catalog

/- SOURCE: Jerusalem Talmud Peah 2:1:4–5.
MODELING: The rule of Yose son of Hanina excludes cross-field dedication. A distinct boundary entails a failed designation only if the particular gift counts as coming from another field. -/

def rule (p : Person) (foreign : Prop) (holy : Prop) := p=«rabbi-yose-b-chanina» ∧ (foreign → ¬holy)

def extension (distinct : Prop) (foreign : Prop) := distinct → foreign

def attribution4 : List String := ["רִבִּי", "יוֹסֵי", "בְּשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָא", "הִפְרִישׁ", "פֵּיאָה", "מִשָּׂדֶה", "לַחֲבֵירָתָהּ", "לֹא", "קָדְשָׁה."]
def attribution5 : List String := ["רִבִּי", "זְעִירָא", "בְּעָא", "קוֹמֵי", "רִבִּי", "יָסָא", "נִתְכַּוֵון", "לְזַכּוֹת", "מִן", "הַמֵּיצָר", "וּשְׁרַע", "מִינָּהּ.", "מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יָסָא", "דְּתַנֵּינָן", "תַּמָּן", "מוֹדִים", "חֲכָמִים", "לְרִבִּי", "עֲקִיבָה", "בְּזוֹרֵעַ", "שֶׁבֶת", "אוֹ", "חַרְדָּל", "בִּשְׁלֹשָׁה", "מְקוֹמוֹת.", "כֵּינִי", "מַתְנִיתָא", "שֶׁבֶת", "בִּשְׁלֹשָׁה", "מְקוֹמוֹת.", "חַרְדָּל", "בִּשְׁלֹשָׁה", "מְקוֹמוֹת.", "שְׁמוּאֵל", "אָמַר", "מִפְּנֵי", "שֶׁאֵין", "הָרִאשׁוֹן", "שֶׁבָּהֶן", "מַמְתִּין", "לָאַחֲרוֹן", "שֶׁבָּהֶן.", "רִבִּי", "יָסָא", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "מִפְּנֵי", "שֶׁדַּרְכָּן", "לִיזָרַע", "עֲרוּגוֹת", "עֲרוּגוֹת", "וְכֹה", "הוּא", "אָמַר", "אָכֵן.", "פְּשִיטָא", "לֵיהּ", "שֶׁהוּא", "מַפְסִיק.", "לֹא", "צִירְכָה", "וְלֹא", "קִידְּשָׁה", "מִשּׁוּם", "פֵּיאָה", "אִילָא", "קִידְּשָׁה.", "תַּנִּי", "רִבִּי", "הוֹשַׁעְיָא", "הִפְרִישׁ", "פֵּיאָה", "מִשָּׂדֶה", "לַחֲבֵרָתָהּ", "לֹא", "קִידְּשָׁה.", "וּשְׁמַע", "מֵימַר", "אֲפִילוּ", "מֵיצָר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution4.drop 0).take 3 = ["רִבִּי", "יוֹסֵי", "בְּשֵׁם"]) else
  if p = «rav-zera» then decide ((attribution5.drop 0).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-assi» then decide ((attribution5.drop 3).take 3 = ["קוֹמֵי", "רִבִּי", "יָסָא"]) else
  if p = «rabbi-akiva» then decide ((attribution5.drop 20).take 2 = ["לְרִבִּי", "עֲקִיבָה"]) else
  if p = «shmuel-(amora)» then decide ((attribution5.drop 36).take 2 = ["שְׁמוּאֵל", "אָמַר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 48).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-oshaya» then decide ((attribution5.drop 72).take 2 = ["רִבִּי", "הוֹשַׁעְיָא"]) else
  false

theorem applyingTheBoundaryExtension (distinct : Prop) (foreign : Prop) (holy : Prop) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-oshaya» = true) ∧
    (rule «rabbi-yose-b-chanina» foreign holy → extension distinct foreign → distinct → ¬holy) := by
  refine ⟨by decide, ?_⟩
  unfold rule extension at *
  grind

theorem whyAnotherPremiseMatters (distinct : Prop) (foreign : Prop) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-oshaya» = true) ∧
    (distinct → ((rule «rabbi-yose-b-chanina» foreign True ∧ rule «rabbi-yose-b-chanina» foreign False) ↔ ¬extension distinct foreign)) := by
  refine ⟨by decide, ?_⟩
  unfold rule extension at *
  grind

end Talmud.BoundaryAndDedication
