import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RedemptionException
open Catalog
set_option autoImplicit false

def responsibility (p : Person) (i g : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((i → ¬g) ∧ (¬i → g))

def attribution11 : List String := ["רִבִּי", "יוֹחָנָן", "כְּרִבִּי.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "כְּרִבִּי", "לָעְזָר", "בֵּי", "רִבִּי", "שִׁמְעוֹן.", "אָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "וְאִין", "יִסְבּוֹר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "כְּרִבִּי", "וּבִלְבַד", "בְּדָבָר", "שֶׁהוּא", "זָקוּק", "לִיתְּנוֹ", "לְכֹהֵן", "אֲבָל", "בְּדָבָר", "שֶׁאֵינוֹ", "זָקוּק", "לִיתְּנוֹ", "לְכֹהֵן", "אוּף", "רִבִּי", "מוֹדֵי", "דְהִיא", "מַתְנִיתָא", "הִפְרִישׁ", "פִּדְיוֹן", "פֶּטֶר", "חֲמוֹר", "וּמֵת", "רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "חַיָיבִין", "בְּאַחֵרָיוּתוֹ", "כְּחָמֵשׁ", "סְלָעִים", "שֶׁל", "בֵּן.", "וַחֲכָמִים", "אוֹמְרִין", "אֵין", "חַיָיבִין", "בְּאַחֵרָיוּתוֹ", "אֶלָּא", "כְפִדְיוֹן", "מַעֲשֵׂר", "שֵׁנִי.", "מוֹדֵי", "רִבִּי", "לִיעֶזֶר", "בְּפִטְרֵי", "חֲמוֹרוֹת", "שֶׁנָּפְלוּ", "לוֹ", "מִבֵּית", "אֲבִי", "אִמּוֹ", "כֹּהֵן", "מִכֵּיוָן", "שֶׁהִפְרִישׁוֹ", "קִדְּשׁוֹ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution11.drop 0).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabi» then decide ((attribution11.drop 2).take 1 = ["כְּרִבִּי."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution11.drop 3).take 6 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "כְּרִבִּי", "לָעְזָר"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((attribution11.drop 7).take 5 = ["כְּרִבִּי", "לָעְזָר", "בֵּי", "רִבִּי", "שִׁמְעוֹן."]) else
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((attribution11.drop 13).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיה"]) else
  false

theorem contrast (i g j v : Prop) (h : responsibility «rabbi-eliezer-b-hyrcanus» i g) (k : responsibility «rabbi-eliezer-b-hyrcanus» j v) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-elazar-b-shimon» = true ∧
     participant «rebbi-abun-b-rebbi-hiyya» = true) ∧
    ((g ↔ v) ↔ (i ↔ j)) := by
  refine ⟨by decide, ?_⟩
  unfold responsibility at *
  grind

theorem limit (i g : Prop) (h : responsibility «rabbi-eliezer-b-hyrcanus» i g) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-elazar-b-shimon» = true ∧
     participant «rebbi-abun-b-rebbi-hiyya» = true) ∧
    ((i ∨ g) ∧ ¬(i ↔ g) ∧ (¬g → i)) := by
  refine ⟨by decide, ?_⟩
  unfold responsibility at *
  grind

end Talmud.RedemptionException
