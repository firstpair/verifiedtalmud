import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NisibisFootwear
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 12:1:8.
MODELING: Condition Yose’s local argument on the procedure actually occurring using one of the two kinds. Distinguish validity from Meir’s prospective objection. -/

def testimony (p : Person) (sandalAvailable : Prop) (sandal : Prop) (shoe : Prop) := p=«rabbi-yose-b-chalafta» ∧ (sandal ∨ shoe) ∧ (sandal → sandalAvailable)

def afterward (shoe : Prop) (valid : Prop) := shoe → valid

def attribution8 : List String := ["חָלְצָה", "בְמַנְעָל", "חֲלִיצָתָהּ", "כְּשֵׁירָה.", "לְמִי", "נִצְרְכָה.", "לְרִבִּי", "מֵאִיר.", "וְרִבִּי", "מֵאִיר", "אָמַר.", "אֵין", "חוֹלְצִין", "בְּמַנְעָל.", "תַּנֵּי.", "אָמַר", "רִבִּי", "יוֹסֵי.", "מַעֲשֶׂה", "שֶׁהָלַכְתִּי", "לִנְצִיבִּין", "וְרָאִיתִי", "שָּׁם", "זָקֵן", "אֶחָד", "וְנַמְתִּי", "לוֹ.", "בָּקִי", "לָךְ", "רִבִּי", "יְהוּדָה", "בֶּן", "בָּתֵירָה", "מִיָּמֶיךָ.", "וְנוֹמֶה", "לִי.", "רִבִּי.", "שּׁוּלְחָנִי", "הָיִיתִי", "בְּעִירִי", "וְעַל", "שּׁוּלְחָנִי", "הָיָה", "תָדִיר.", "וְנַמְתִּי", "לוֹ.", "[רָאִיתוֹ]", "חוֹלֵץ", "בְּיָמֶיךָ.", "בְּמָה", "הָיָה", "חוֹלֵץ.", "בְּמַנְעָל", "אוֹ", "בְסַנְדָּל.", "אָמַר", "[לִי].", "רִבִּי.", "וְכִי", "יֵשּׁ", "סַנְדָּל", "בִּמְקוֹמֵינוּ.", "וְאָמַרְתִּי.", "מָה", "רָאָה", "רִבִּי", "מֵאִיר", "לוֹמַר.", "אֵין", "חוֹלְצִין", "בְּמַנְעָל."]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution8.drop 6).take 2 = ["לְרִבִּי", "מֵאִיר."]) else
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((attribution8.drop 29).take 4 = ["רִבִּי", "יְהוּדָה", "בֶּן", "בָּתֵירָה"]) else
  false

theorem localDeduction (sandalAvailable : Prop) (sandal : Prop) (shoe : Prop) (valid : Prop) : (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-betera-(i)» = true) ∧
    (testimony «rabbi-yose-b-chalafta» sandalAvailable sandal shoe → ¬sandalAvailable → afterward shoe valid → shoe ∧ valid) := by
  refine ⟨by decide, ?_⟩
  unfold testimony afterward at *
  grind

theorem evidenceNeeded (sandalAvailable : Prop) (sandal : Prop) (shoe : Prop) (valid : Prop) : (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-betera-(i)» = true) ∧
    (testimony «rabbi-yose-b-chalafta» sandalAvailable sandal shoe → afterward shoe valid → ¬valid → sandalAvailable ∧ sandal ∧ ¬shoe) := by
  refine ⟨by decide, ?_⟩
  unfold testimony afterward at *
  grind

end Talmud.NisibisFootwear
