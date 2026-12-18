import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RemovalRisk
open Catalog
set_option autoImplicit false

def exception (p : Person) (m d a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((a ↔ ¬m ∧ d))

def attribution4 : List String := ["נִיחָא", "טְהוֹרִין", "יִירְקָבוּ", "טְמֵאִין", "יִירְקָבוּ.", "עַל", "דַּעְתֵּיהּ", "דְּחִזְקִיָּה", "נִיחָא.", "עַל", "דַּעֲתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "יִדָּלֵק.", "סָבַר", "רִבִּי", "יוֹחָנָן", "כְּהָדָא", "דְרִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "שֶׁמָּא", "יִמָּצֵא", "בָּהֶן", "עֲלִיָיה", "וּבְדָבָר", "שֶׁאֵין", "דַּרְכּוֹ", "לְהִבָּלֵל.", "אֲבָל", "בְּדָבָר", "שֶׁדַּרְכּוֹ", "לְהִבָּלֵל", "שֶׁמָּא", "יִמָּצֵא", "בָּהֶן", "תְּקָלָה."]

def participant (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((attribution4.drop 7).take 1 = ["דְּחִזְקִיָּה"]) else
  if p = «rabbi-yose-b-chanina» then decide ((attribution4.drop 18).take 4 = ["דְרִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה"]) else
  false

theorem necessary (m d a : Prop) (h : exception «rabbi-yochanan-b-napacha» m d a) (x : a) : (participant «hizkiyah-b-hiyya» = true ∧
     participant «rabbi-yose-b-chanina» = true) ∧
    (¬m ∧ ¬(¬d ∨ m)) := by
  refine ⟨by decide, ?_⟩
  unfold exception at *
  grind

theorem failure (d : Prop) : (participant «hizkiyah-b-hiyya» = true ∧
     participant «rabbi-yose-b-chanina» = true) ∧
    (exception «rabbi-yochanan-b-napacha» True (¬d) False ∧ ¬exception «rabbi-yochanan-b-napacha» True d True) := by
  refine ⟨by decide, ?_⟩
  unfold exception at *
  grind

end Talmud.RemovalRisk
