import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CasualMeal
open Catalog
set_option autoImplicit false

def practice (p : Person) (r t : Prop) := p=«shimon-bar-yochai» ∧ (r → t)

def attribution2 : List String := ["הלכה:", "רַב", "חִיָיא", "בַּר", "אַשִּׁי", "בְשֵׁם", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "דְּרִבִּי", "שִׁמְעוֹן", "הִיא.", "אִין", "כְּרִבִּי", "שִׁמְעוֹן", "לָמָּה", "לִי", "עֲרַאי", "אֲפִילוּ", "קֶבַע.", "אֶלָּא", "בְגִין", "דְּאָמַר", "רִבִּי", "יִרְמְיָה", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנַָן", "מוֹדֶה", "רִבִּי", "שִׁמְעוֹן", "שֶׁהוּא", "מַפְרִישׁ", "מַעְשְׂרוֹתָיו", "מֵהֲלָכָה", "לְפוּם", "כֵּן", "צָרְכִינָן", "מֵימַר", "דְּרִבִּי", "שִׁמְעוֹן", "הִיא."]

def participant (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((attribution2.drop 1).take 4 = ["רַב", "חִיָיא", "בַּר", "אַשִּׁי"]) else
  if p = «rabbi-abahu» then decide ((attribution2.drop 6).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution2.drop 9).take 4 = ["רִבִּי", "יוֹחָנָן", "דְּרִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution2.drop 25).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution2.drop 27).take 3 = ["רִבִּי", "חִיָיה", "בְשֵׁם"]) else
  false

theorem contrast (t : Prop) : (participant «rav-chiya-b-ashi» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    ((practice «shimon-bar-yochai» False t ∧ ¬ practice «shimon-bar-yochai» True t) ↔ ¬t) := by
  refine ⟨by decide, ?_⟩
  unfold practice at *
  grind

theorem limits (r t : Prop) (x : practice «shimon-bar-yochai» r t) (y : ¬t) : (participant «rav-chiya-b-ashi» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    (¬r ∧ practice «shimon-bar-yochai» r True ∧ ¬ practice «shimon-bar-yochai» (¬r) t) := by
  refine ⟨by decide, ?_⟩
  unfold practice at *
  grind

end Talmud.CasualMeal
