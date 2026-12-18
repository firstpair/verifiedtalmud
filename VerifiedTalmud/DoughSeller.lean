import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DoughSeller
open Catalog
set_option autoImplicit false

def coverage (p : Person) (d b s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (d ∧ b ∧ ¬s)

def attribution21 : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן", "בְּשָׁעָה", "שֶׁגָּזְרוּ", "עַל", "הַדְּמַאי", "לֹא", "גָזְרוּ", "עַל", "דְּבָרִים", "הַלָלּוּ.", "אָמַר", "רִבִּי", "הוֹשַׁעְיָא", "אֵימַת", "קֳדָשִׁים", "עָלָיו", "וְאֵינוֹ", "נוֹתֵן", "לַכֹּהֵן", "דָּבָר", "שֶׁאֵינוֹ", "מְתוּקָּן.", "וְחַלַּת", "עַם", "הָאָרֶץ", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "הוֹשַׁעְיָא", "בְּחַלַּת", "עַם", "הָאָרֶץ", "הִיא", "מַתְנִיתָא.", "אֲבָל", "חָבֵר", "שֶׁלָּקַח", "עִיסָּה", "מֵעַם", "הָאָרֶץ", "וְהִפְרִישׁ", "חַלָּתָהּ", "לֹא.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "הִיא", "הָדָא", "הִיא", "הָדָא.", "וְהַמְדוּמָע", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "הוֹשַׁעְיָא", "בְּפֵירוֹת", "עַם", "הָאָרֶץ", "הִיא", "מַתְנִיתָא.", "אֲבָל", "חָבֵר", "שֶׁלָּקַח", "פֵּירוֹת", "מֵעַם", "הָאָרֶץ", "וְנִדְמְעוּ", "לֹא.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "הִיא", "הָדָה", "הִיא", "הָדָה.", "מַאן", "נְפַק", "מִבֵּינֵיהוֹן", "סְאָה", "עוֹלָה", "מִתּוֹךְ", "מֵאָה", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "חַיֶיבֶת", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "הוֹשַׁעְיָא", "פְטוּרָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((attribution21.drop 12).take 3 = ["אָמַר", "רִבִּי", "הוֹשַׁעְיָא"]) else
  false

theorem sale (d b s : Prop) (x : coverage «rabbi-yochanan-b-napacha» d b s) : (participant «rabbi-oshaya» = true) ∧
    ((d ↔ b) ∧ ¬(b → s)) := by
  refine ⟨by decide, ?_⟩
  unfold coverage at *
  grind

theorem comparison (d b s u v : Prop) (x : coverage «rabbi-yochanan-b-napacha» d b s) (y : ¬u ∧ v) : (participant «rabbi-oshaya» = true) ∧
    (¬(b → u) ∧ ¬(v → s) ∧ ¬(d → u)) := by
  refine ⟨by decide, ?_⟩
  unfold coverage at *
  grind

end Talmud.DoughSeller
