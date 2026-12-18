import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ChildhoodMemory
open Catalog
set_option autoImplicit false

def origin (p : Person) (_home floor : Prop) :=
  p = «rabbi-chiyya» ∧ ¬floor

def attribution3 : List String := ["וְחָשׁ", "לוֹמַר.", "שֶׁמָּא", "עֶבֶד", "הוּא.", "הָדָא", "מְסַיְיעָא", "לְהַהִיא", "דָמַר", "רִבִּי", "חָמָא", "בַּר", "עוּקְבָּא", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֵּרִבִּי", "חֲנִינָה.", "אָסוּר", "לָאָדָם", "לְלַמֵּד", "אֶת", "עַבְדּוֹ", "תוֹרָה.", "לֹא", "כֵן", "אָמַר", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רַב", "יִרְמְיָה.", "הָעֶבֶד", "עוֹלֶה", "מִשִּׁבְעָה", "קִרְייוֹת.", "וַיְדַבֵּר", "עוֹלֶה", "מִ[גֹ]", "פְסוּקִים.", "תִּיפְתָּר", "שֶׁלָּמַד", "מֵאֵילָיו", "אוֹ", "שֶׁלִּמְּדוֹ", "רַבּוֹ", "כְטֶבִי.", "וְחָשׁ", "לוֹמַר.", "שֶׁמָּא", "עֶבֶד", "הוּא.", "מְסַיְיעָא", "לְהַהִיא", "דְתַנֵּי", "רִבִּי", "חִיָיה.", "נָשִׁים", "וַעֲבָדִים", "אֵינָן", "חוֹלְקִין", "עַל", "הַגּוֹרֶן", "אֲבָל", "נוֹתְנִין", "לוֹ", "מַתְּנוֹת", "כְּהוּנָּה", "וּלְוִיָיה", "מִתּוֹךְ", "הַבַּיִת."]

def participant (p : Person) : Bool :=
  if p = «rebbi-hamai-b-uqba» then decide ((attribution3.drop 9).take 4 = ["רִבִּי", "חָמָא", "בַּר", "עוּקְבָּא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((attribution3.drop 14).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּרִבִּי", "חֲנִינָה."]) else
  if p = «rav-zera» then decide ((attribution3.drop 27).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution3.drop 30).take 2 = ["רַב", "יִרְמְיָה."]) else
  if p = «tavi» then decide ((attribution3.drop 46).take 1 = ["כְטֶבִי."]) else
  false

theorem contrast (h f : Prop) : (participant «rebbi-hamai-b-uqba» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «tavi» = true) ∧
    (origin «rabbi-chiyya» h f ∧ h ↔ h ∧ ¬f) := by
  refine ⟨by decide, ?_⟩
  unfold origin at *
  grind

theorem independent (a b : Prop) :
    (participant «rebbi-hamai-b-uqba» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «tavi» = true) ∧
    ((origin «rabbi-chiyya» True a ↔ origin «rabbi-chiyya» False b) ↔ (a ↔ b)) := by
  refine ⟨by decide, ?_⟩
  unfold origin at *
  grind

end Talmud.ChildhoodMemory
