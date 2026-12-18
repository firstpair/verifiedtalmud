import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MourningVisitors
open Catalog
set_option autoImplicit false

def keep (p : Person) (d : Nat) (v : Prop) := d≤7 ∧ (p=«rabbi-eliezer-b-hyrcanus» ∧ 2≤d ∧ ¬v ∨ p=«rabbi-yehoshua-b-hananyah» ∧ 3≤d)

def attribution6 : List String := ["אָבֵל", "בַּיּוֹם", "הָרִאשׁוֹן", "אֵינוֹ", "נוֹתֵן", "תְּפִילִּין.", "בַּיּוֹם", "הַשֵּׁינִי", "הוּא", "נוֹתֵן", "תְּפִילִּין.", "אִם", "בָּאוּ", "פָנִים", "חֲדָשׁוֹת", "חוֹלְצָן", "כָּל", "שִׁבְעָה.", "דִּבְרֵי", "רִבִּי", "לִיעֶזֶר.", "רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר.", "בַּיּוֹם", "הָרִאשׁוֹן", "וּבַיּוֹם", "הַשֵּׁינִי", "אֵינוֹ", "נוֹתֵן", "תְּפִילִּין.", "בַּשְּׁלִישִׁי", "הוּא", "נוֹתֵן", "תְּפִילִּין.", "אִם", "בָּאוּ", "פָנִים", "חֲדָשׁוֹת", "אֵינוֹ", "חוֹלְצָן.", "אִם", "בַּיּוֹם", "הַשֵּׁינִי", "אֵינוֹ", "נוֹתֵן", "תְּפִילִּין.", "צוֹרְכָה", "מֵימַר", "מִי", "שֶׁמֵּתוֹ", "מוּטַּל", "לְפַנָיו.", "אֶלָּא", "בְגִין", "דְתַנָּא", "דָא", "תַנָּא", "דָא.", "רִבִּי", "זְעוּרָה", "מַר", "עוּקְּבָּן", "בְּשֵׁם", "שְׁמוּאֵל.", "רִבִּי", "זְעוּרָה", "רַב", "יִרְמְיָה", "בְשֵׁם", "רַב.", "הֲלָכָה", "כְרִבִּי", "לִיעֶזֶר", "בִּנְתִינָה", "וּכְרִבִּי", "יְהוֹשֻׁעַ", "בַּחֲלִיצָה.", "רִבִּי", "זְעוּרָה", "בָּעֵי.", "אִם", "נָתַן", "בַּיּוֹם", "הַשֵּׁינִי", "כְּרִבִּי", "לִיעֶזֶר", "מָהוּ", "שֶׁיֵּעָשֶׂה", "רִבִּי", "לִיעֶזֶר", "כְּרִבִּי", "יְהוֹשֻׁעַ", "שֶׁלֹּא", "לַחֲלוֹץ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "וְכֵינִי.", "אִם", "נָתַן", "בַּיּוֹם", "הַשֵּׁינִי", "כְּרִבִּי", "לִיעֶזֶר", "נַעֲשֶׂה", "רִבִּי", "לִיעֶזֶר", "כְּרִבִּי", "יְהוֹשֻׁעַ", "שֶׁלֹּא", "לַחֲלוֹץ.", "אִין", "כֵּינִי", "נֹאמַר.", "הֲלָכָה", "כֵרִבִּי", "לִיעֶזֶר."]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution6.drop 78).take 3 = ["רִבִּי", "זְעוּרָה", "בָּעֵי."]) else
  if p = «mar-uqban-mourning» then decide ((attribution6.drop 61).take 2 = ["מַר", "עוּקְּבָּן"]) else
  if p = «shmuel-(amora)» then decide ((attribution6.drop 63).take 2 = ["בְּשֵׁם", "שְׁמוּאֵל."]) else
  if p = «rav-jeremiah-mourning» then decide ((attribution6.drop 67).take 2 = ["רַב", "יִרְמְיָה"]) else
  if p = «rav» then decide ((attribution6.drop 69).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution6.drop 96).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem visitors (d : Nat) (v : Prop) : (participant «rav-zera» = true ∧
     participant «mar-uqban-mourning» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-jeremiah-mourning» = true ∧
     participant «rav» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    ((keep «rabbi-yehoshua-b-hananyah» d v ∧ ¬keep «rabbi-eliezer-b-hyrcanus» d v) ↔ 3≤d ∧ d≤7 ∧ v) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold keep at *
  grind

theorem early (d : Nat) (v : Prop) : (participant «rav-zera» = true ∧
     participant «mar-uqban-mourning» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-jeremiah-mourning» = true ∧
     participant «rav» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    ((keep «rabbi-eliezer-b-hyrcanus» d v ∧ ¬keep «rabbi-yehoshua-b-hananyah» d v) ↔ d=2 ∧ ¬v) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold keep at *
  grind

end Talmud.MourningVisitors
