import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GrainRestitution
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 2:1:3.
MODELING: Model Rav's good-grain obligation. Yose's inference against remixing requires the premise that permission to restore the impurities would remove the duty to supply good grain. -/

def charge (p : Person) (removed : Prop) (good : Prop) := p=rav ∧ (removed → good)

def bridge (good : Prop) (restore : Prop) := restore → ¬good

def attribution3 : List String := ["מַה", "נָן", "קַיָימִין.", "אִם", "בְּמִתְכַּוֵּין", "לְזֶרַע", "אֲפִילוּ", "חִיטָּה", "אַחַת", "אָסוּר.", "אִם", "לְעָרֵב", "אֲפִילוּ", "כָּל", "שֶׁהוּא", "אָסוּר", "לְעָרֵב.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "אַבָּא", "בַּר", "חִיָיא", "בְשֵׁם", "רַב", "הַבּוֹרֵר", "צְרוֹרוֹת", "מִתּוֹךְ", "כֵּירִיּוֹ", "שֶׁל", "חֲבֵירוֹ", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "חִיטִּין", "יָפוֹת", "תַּחְתֵּיהֶן.", "אָמַר", "רִבִּי", "יוֹסֵי", "זֹאת", "אוֹמֶרֶת", "שֶׁהוּא", "אָסוּר", "לְעָרֵב.", "אִם", "אָמַר", "אַתְּ", "שֶׁמּוּתָּר", "לְעָרֵב", "לָמָּה", "לִי", "חִיטִּין", "יָפוֹת", "תַּחְתֵּיהֶן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((attribution3.drop 17).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rav-abba-b-hiyya» then decide ((attribution3.drop 21).take 3 = ["אַבָּא", "בַּר", "חִיָיא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution3.drop 39).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem proofOfExclusion (removed : Prop) (good : Prop) (restore : Prop) : (participant «rabbi-yaakov-b-acha» = true ∧
     participant «rav-abba-b-hiyya» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (charge rav removed good → bridge good restore → removed → ¬restore) := by
  refine ⟨by decide, ?_⟩
  unfold charge bridge at *
  grind

theorem missingImplication (removed : Prop) (good : Prop) (restore : Prop) : (participant «rabbi-yaakov-b-acha» = true ∧
     participant «rav-abba-b-hiyya» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (removed → good → charge rav removed good ∧ (¬bridge good restore ↔ restore)) := by
  refine ⟨by decide, ?_⟩
  unfold charge bridge at *
  grind

end Talmud.GrainRestitution
