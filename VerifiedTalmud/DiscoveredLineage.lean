import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DiscoveredLineage
open Catalog
set_option autoImplicit false

def service (p : Person) (d r v : Prop) := p=«rabbi-yannai» ∧ ((d ∨ r → v))

def attribution4 : List String := ["רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יַנַּאי", "זֶה", "אֶחָד", "מִשָּׁלֹשׁ", "מִדְרָשׁוֹת", "שֶׁהֵן", "מְחֻוָורִין", "בַּתּוֹרָה.", "וּבָאתָ", "אֶל", "הַכֹּהֵן", "אֲשֶׁר", "יִהְיֶה", "בַּיָּמִים", "הָהֵם.", "וְכִי", "יֵשׁ", "כֹהֵן", "עַכְשָׁיו", "וְאֵין", "כֹּהֵן", "לְאַחַר", "זְמָן.", "וְאֵי", "זֶה", "זֶה", "זֶה", "שֶׁהָיָה", "עוֹמֵד", "וּמַקְרִיב", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ", "וְנוֹדַע", "שֶׁהוּא", "בֶּן", "גְּרוּשָׁה", "אוֹ", "בֶן", "חֲלוּצָה", "שֶׁעֲבוֹדָתוֹ", "כְּשֵׁירָה.", "אָמַר", "רַב", "וּפוֹעַל", "יָדָיו", "תִּרְצֶה", "כָּל", "שֶׁהוּא", "מִזַּרְעוֹ", "שֶׁל", "לֵוִי", "עֲבוֹדָתוֹ", "כְּשֵׁירָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution4.drop 0).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rav» then decide ((attribution4.drop 46).take 2 = ["אָמַר", "רַב"]) else
  if p = «levi» then decide ((attribution4.drop 53).take 3 = ["מִזַּרְעוֹ", "שֶׁל", "לֵוִי"]) else
  false

theorem challenge (d r v : Prop) (x : service «rabbi-yannai» d r v) (h : ¬v) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav» = true ∧
     participant «levi» = true) ∧
    (¬d ∧ ¬r) := by
  refine ⟨by decide, ?_⟩
  unfold service at *
  grind

theorem limits (d r : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav» = true ∧
     participant «levi» = true) ∧
    ((service «rabbi-yannai» d r True ∧ service «rabbi-yannai» d r False) ↔ ¬d ∧ ¬r) := by
  refine ⟨by decide, ?_⟩
  unfold service at *
  grind

end Talmud.DiscoveredLineage
