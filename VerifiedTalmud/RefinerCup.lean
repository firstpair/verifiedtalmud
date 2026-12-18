import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RefinerCup
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 8:3:10.
MODELING: Test Hoshaia’s concern against Johanan’s restriction. Allow gracious examination to avert loss as suggested by the reply. -/

def limit (p : Person) (levi : Prop) (examined : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (examined → levi)

def redress (examined : Prop) (grace : Prop) (loss : Prop) := (examined ∧ grace → ¬loss)

def attribution10 : List String := ["רִּבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "אַף", "לְעָתִיד", "לָבוֹא", "אֵין", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "נִזְקַק", "אֶלָּא", "לְשִׁבְטוֹ", "שֶׁלְּלֵוִי.", "מֵאי", "טַעֲמָא.", "וְיָשַׁב", "מְצָרֵף", "וּמְטַהֵר", "כֶּסֶף", "וְטִהַר", "אֶת", "בְּנֵי", "לֵוִי", "וְזִקַּק", "אוֹתָם", "כול׳.", "אָמַר", "רִבִּי", "זְעוּרָה.", "כְּאָדָם", "שֶׁהוּא", "שׁוֹתֶה", "בְּכוֹס", "נָקִי.", "אָמַר", "רַב", "הוֹשַׁעְיָה.", "בְּגִין", "דַּאֲנָן", "לְוִיִים", "נַפְסִיד.", "אָמַר", "רִבִּי", "חֲנִינָה", "בְּרֵיהּ", "דְּרִבִּי", "אַבָּהוּ.", "אַף", "לְעָתִיד", "לָבוֹא", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "עוֹשֶׂה", "עִמָּהֶן", "צְדָקָה.", "וּמַה", "טַעֲֲמָא.", "וְהָיוּ", "לַיי", "מַגִּישֵׁי", "מִנְחָה", "בִּצְדָקָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((attribution10.drop 0).take 2 = ["רִּבִּי", "יָסָא"]) else
  if p = «rav-zera» then decide ((attribution10.drop 30).take 2 = ["רִבִּי", "זְעוּרָה."]) else
  if p = «rav-hoshaya» then decide ((attribution10.drop 38).take 2 = ["רַב", "הוֹשַׁעְיָה."]) else
  if p = «rebbi-hananiah-b-rebbi-abbahu» then decide ((attribution10.drop 45).take 5 = ["רִבִּי", "חֲנִינָה", "בְּרֵיהּ", "דְּרִבִּי", "אַבָּהוּ."]) else
  if p = «rabbi-abahu» then decide ((attribution10.drop 48).take 2 = ["דְּרִבִּי", "אַבָּהוּ."]) else
  false

theorem vulnerableClaim (levi : Prop) (examined : Prop) (grace : Prop) (loss : Prop) : (participant «rabbi-assi» = true ∧
     participant «rav-zera» = true ∧
     participant «rav-hoshaya» = true ∧
     participant «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     participant «rabbi-abahu» = true) ∧
    (limit «rabbi-yochanan-b-napacha» levi examined → redress examined grace loss → examined → loss → levi ∧ ¬grace) := by
  refine ⟨by decide, ?_⟩
  unfold limit redress at *
  grind

theorem possibleDistinction (levi : Prop) (grace : Prop) (loss : Prop) : (participant «rabbi-assi» = true ∧
     participant «rav-zera» = true ∧
     participant «rav-hoshaya» = true ∧
     participant «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     participant «rabbi-abahu» = true) ∧
    (levi → grace → (limit «rabbi-yochanan-b-napacha» levi True ∧ redress True grace loss ↔ ¬loss)) := by
  refine ⟨by decide, ?_⟩
  unfold limit redress at *
  grind

end Talmud.RefinerCup
