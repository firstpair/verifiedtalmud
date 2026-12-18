import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BenjaminChoice
open Catalog
set_option autoImplicit false

def choice (p : Person) (c b h e : Prop) := p=«rabbi-chiyya» ∧ ((h → b) ∧ (c → ¬(e ∧ b)))

def attribution4 : List String := ["רִבִּי", "חִיָיה", "רַבָּה", "אָמַר", "לְרִבִּי", "שִׁמְעוֹן", "בְּרִבִּי.", "אֲנִי", "שָׁמַעְתִּי", "מֵאָבִיךָ", "שֶׁכָּל", "חוּפּוֹת", "[שֶׁהָיוּ]", "לָא", "הָיוּ", "אֶלָּא", "בְתוֹךְ", "חֶלְקוֹ", "שֶׁלְבִּנְיָמִין.", "מַה", "טַעֲמָא.", "וּבֵין", "כְּתֵיפָיו", "שָׁכֵן.", "וְהָא", "כְתִיב", "וַיִּמְאַס", "בְּאֹהֶל", "יוֹסֵף", "וּבְשֵׁבֶט", "אֶפְרַיִם", "לֹא", "בָחָר.", "וַיִּבְחַר", "בְּשֵׁבֶט", "יְהוּדָה.", "וְכִי", "בִיהוּדָה", "בָחַר.", "אֶלָּא", "בְחִירָה", "וּבְחִירָה.", "מַה", "בְחִירָה", "שֶׁנֶּאֱמַר", "לְהַלָּן", "בִּנְיָמִן", "בִּכְלָל.", "אַף", "בְחִירָה", "שֶׁנֶּאֱמַר", "כָאן", "בִּנְיָמִן", "בִּכְלָל.", "רִבִּי", "יוֹנָה", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "וּרְצוֹן", "שׁוֹכְנֵי", "סְנֶה.", "קֳדָשִׁים", "הַמְרַצִּין", "נֶאֱכָלִין", "בְּחֶלְקוֹ", "שֶׁלְיוֹסֵף.", "אָמַר", "רִבִּי", "אֶבְדַּוּמָא", "דְּצִיפּוֹרִין.", "כְּרֹאשׁ", "תּוֹר", "הָיָה", "נִכְנַס", "מִתּוֹךְ", "חֶלְקוֹ", "שֶׁלְיוֹסֵף", "לְתוֹךְ", "חֶלְקוֹ", "שֶׁלְבִּנְיָמִן", "וְהָיָה", "הַמִּזְבֵּחַ", "נָתוּן", "עָלָיו.", "מַה", "טַעַם.", "וְנָסַב", "הַגְּבוּל", "מִזְרָחָה", "תַּאֲנַת", "שִׁילֹה.", "עַד", "אַיסִכּוּפִּיָּה", "דְּשִׁילֹה.", "רִבִּי", "יוֹנָה", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "וּרְצוֹן", "שׁוֹכְנֵי", "סְנֶה.", "שֶׁשָּׁרַת", "שְׁכִינָה", "בְּסַנְאָיו", "שְׁלְיוֹסֵף."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-rabbi» then decide ((attribution4.drop 4).take 3 = ["לְרִבִּי", "שִׁמְעוֹן", "בְּרִבִּי."]) else
  if p = «rabi» then decide ((attribution4.drop 9).take 1 = ["מֵאָבִיךָ"]) else
  if p = «benjamin» then decide ((attribution4.drop 17).take 2 = ["חֶלְקוֹ", "שֶׁלְבִּנְיָמִין."]) else
  if p = «joseph» then decide ((attribution4.drop 27).take 2 = ["בְּאֹהֶל", "יוֹסֵף"]) else
  if p = «ephraim» then decide ((attribution4.drop 29).take 2 = ["וּבְשֵׁבֶט", "אֶפְרַיִם"]) else
  if p = «judah» then decide ((attribution4.drop 34).take 2 = ["בְּשֵׁבֶט", "יְהוּדָה."]) else
  if p = «rabbi-yonah» then decide ((attribution4.drop 54).take 13 = ["רִבִּי", "יוֹנָה", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "וּרְצוֹן", "שׁוֹכְנֵי", "סְנֶה.", "קֳדָשִׁים"]) else
  if p = «rabbi-abahu» then decide ((attribution4.drop 101).take 11 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "וּרְצוֹן", "שׁוֹכְנֵי", "סְנֶה.", "שֶׁשָּׁרַת"]) else
  if p = «rabbi-yose-b-chanina» then decide ((attribution4.drop 59).take 8 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "וּרְצוֹן", "שׁוֹכְנֵי", "סְנֶה.", "קֳדָשִׁים"]) else
  if p = «rebbi-eudaimon-of-sepphoris» then decide ((attribution4.drop 72).take 3 = ["רִבִּי", "אֶבְדַּוּמָא", "דְּצִיפּוֹרִין."]) else
  false

theorem reading (c b h e : Prop) (x : choice «rabbi-chiyya» c b h e) (y : c ∧ h) : (participant «rabbi-shimon-b-rabbi» = true ∧
     participant «rabi» = true ∧
     participant «benjamin» = true ∧
     participant «joseph» = true ∧
     participant «ephraim» = true ∧
     participant «judah» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rebbi-eudaimon-of-sepphoris» = true) ∧
    (b ∧ ¬e) := by
  refine ⟨by decide, ?_⟩
  unfold choice at *
  grind

theorem objection (c h e : Prop) : (participant «rabbi-shimon-b-rabbi» = true ∧
     participant «rabi» = true ∧
     participant «benjamin» = true ∧
     participant «joseph» = true ∧
     participant «ephraim» = true ∧
     participant «judah» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rebbi-eudaimon-of-sepphoris» = true) ∧
    ((choice «rabbi-chiyya» c True h e ∨ choice «rabbi-chiyya» c False h e) ↔ ¬(c ∧ h ∧ e)) := by
  refine ⟨by decide, ?_⟩
  unfold choice at *
  grind

end Talmud.BenjaminChoice
