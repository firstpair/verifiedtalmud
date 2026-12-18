import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SecondPerformance
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:1:3.
MODELING: Read the Meir analogy as transferring a duty to repeat within the initial three months, without deciding retrospective validity. -/

def argument (p : Person) (elapsed : Nat) (precedent : Prop) (transfer : Prop) (again : Prop) := p=«rabbi-meir» ∧ (precedent ∧ transfer ∧ elapsed<3 → again)

def attribution3 : List String := ["חָלַץ", "בְּתוֹךְ", "שְׁלֹשָׁה", "חֳדָשִׁים", "מַהוּ", "שֶׁתְּהֵא", "צְרִיכָה", "לְאַחַר", "שְׁלֹשָׁה", "חֳדָשִים.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "קְטַנָּה", "שֶׁחָלְצָה", "תַחֲלוֹץ", "מִשֶׁתַּגְדִּיל.", "וְאִם", "חָלְצָה", "חֲלִיצָתָהּ", "כְּשֵׁירָה.", "רִבִּי", "מָנָא", "אָמַר", "לָהּ", "סְתָם.", "רִבִּי", "יִצְחָק", "בְרֵיהּ", "דְּרִבִּי", "חִיָיה", "מָטֵי", "בָהּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "דְרִבִּי", "מֵאִיר", "הִיא.", "דְּרִבִּי", "מֵאִיר", "אָמַר.", "אֵין", "חוֹלְצִין", "וְאֵין", "מְיַיבְּמִין", "אֶת", "הַקְּטַנָּה", "שֶׁמָּא", "תִימָּצֵא", "אַיְילוֹנִית.", "כְּמַה", "דְאַתְּ", "אָמַר", "תַּמָּן.", "אַף", "עַל", "פִּי", "שֶׁחָלְצָה", "חוֹלֶצֶת.", "וְהָכָא", "נַמֵּי", "אַף", "עַל", "פִּי", "שֶׁחָלְצָה", "חוֹלֶצֶת."]

def participant (p : Person) : Bool :=
  if p = «mana-second-halitzah» then decide ((attribution3.drop 21).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rebbi-isaac-b-rebbi-hiyya» then decide ((attribution3.drop 26).take 5 = ["רִבִּי", "יִצְחָק", "בְרֵיהּ", "דְּרִבִּי", "חִיָיה"]) else
  if p = «rabbi-chiyya» then decide ((attribution3.drop 29).take 2 = ["דְּרִבִּי", "חִיָיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution3.drop 34).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem noRepetition (elapsed : Nat) (precedent : Prop) (transfer : Prop) (again : Prop) : (participant «mana-second-halitzah» = true ∧
     participant «rebbi-isaac-b-rebbi-hiyya» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (argument «rabbi-meir» elapsed precedent transfer again → precedent → transfer → ¬again → 3≤elapsed) := by
  refine ⟨by decide, ?_⟩
  unfold argument at *
  grind

theorem lastContestedMonth (elapsed : Nat) : (participant «mana-second-halitzah» = true ∧
     participant «rebbi-isaac-b-rebbi-hiyya» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬argument «rabbi-meir» elapsed True True False ∧ argument «rabbi-meir» (elapsed+1) True True False ↔ elapsed=2) := by
  refine ⟨by decide, ?_⟩
  unfold argument at *
  grind

end Talmud.SecondPerformance
