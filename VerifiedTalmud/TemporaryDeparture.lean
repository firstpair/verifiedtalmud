import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TemporaryDeparture
open Catalog
set_option autoImplicit false

def sign (p : Person) (i t x : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((i → ¬x) ∧ (¬i ∧ ¬t → x))

def attribution6 : List String := ["רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "זֶה", "סִימָן.", "כָּל", "זְמַן", "שֶׁהָאָרוֹן", "מִבִּפְנִים", "הַבָּמוֹת", "אֲסוּרוֹת.", "יָצָא", "הַבָּמוֹת", "מוּתָּרוֹת.", "רִבִּי", "זְעוּרָא", "בְעָא", "קוֹמֵי", "רִבִּי", "יָסָא.", "אֲפִילוּ", "לְשָׁעָה.", "כְּגוֹן", "הַהוּא", "דְּעֵילִי.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יֹוחָנָן.", "שָׁם", "שָׁם.", "מַה", "שָׁם", "שֶׁנֶּאֱמַר", "לְהַלָּן", "הַבָּמוֹת", "אֲסוּרוֹת.", "אַף", "שָׁם", "שֶׁנֶּאֱמַר", "כָּאן", "הַבָּמוֹת", "אֲסוּרוֹת.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "מֶעַתָּה", "אִם", "אֵין", "אָרוֹן", "אֵין", "פֶּסַח.", "אָמַר", "רִבִּי", "יוֹסִי", "בֵּירִבִּי", "בּוּן.", "אַזְכָּרָה", "אַזְכָּרָה.", "מַה", "אַזְכָּרָה", "שֶׁנֶּאֱמַר", "לְהַלָּן", "הַבָּמוֹת", "אֲסוּרוֹת.", "אַף", "אַזְכָּרָה", "שֶׁנֶּאֱמַר", "כָּאן", "הַבָּמוֹת", "אֲסוּרוֹת.", "וְכֵן", "הָיָה", "רִבִּי", "יוּדָה", "וְרִבִּי", "שִׁמְעוֹן", "אוֹמְרִים.", "מַעֲשֵׂר", "שֵׁינִי", "בְּנוֹב", "וּבְגִבְעוֹן.", "נִיחָה", "כְרִבִּי", "יוּדָה.", "דְּרִבִּי", "יוּדָה", "אָמַר.", "חַטָּאת", "פֶּסַח", "לְיָחִיד", "בְּבָמָה", "גְדוֹלָה.", "אֵין", "חַטָּאת", "פֶּסַח", "לְיָחִיד", "בְּבָמָה", "קְטַנָּה.", "כְּרִבִּי", "שִׁמְעוֹן.", "דְּרִבִּי", "שִׁמְעוֹן", "אָמַר.", "אַף", "הַצִּיבּוּר", "אֵינוֹ", "מֵבִיא", "אֶלָּא", "מַה", "שֶׁקָּבַע", "עָלָיו", "הַכָּתוּב.", "סָבַר", "רִבִּי", "שִׁמְעוֹן.", "מִשֶּׁנִּקֵבַּע", "מַעֲשֵׂר", "שֵׁינִי", "עוֹד", "לֹא", "פָסַק."]

def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((attribution6.drop 0).take 3 = ["רִבִּי", "יָסָא", "בְשֵׁם"]) else
  if p = «rav-zera» then decide ((attribution6.drop 16).take 2 = ["רִבִּי", "זְעוּרָא"]) else
  if p = «eli» then decide ((attribution6.drop 26).take 1 = ["דְּעֵילִי."]) else
  if p = «rabbi-abahu» then decide ((attribution6.drop 27).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution6.drop 46).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution6.drop 61).take 4 = ["רִבִּי", "יוֹסִי", "בֵּירִבִּי", "בּוּן."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution6.drop 81).take 3 = ["רִבִּי", "יוּדָה", "וְרִבִּי"]) else
  if p = «shimon-bar-yochai» then decide ((attribution6.drop 83).take 3 = ["וְרִבִּי", "שִׁמְעוֹן", "אוֹמְרִים."]) else
  false

theorem question (i t : Prop) : (participant «rabbi-assi» = true ∧
     participant «rav-zera» = true ∧
     participant «eli» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((sign «rabbi-yochanan-b-napacha» i t True ∧ sign «rabbi-yochanan-b-napacha» i t False) ↔ ¬i ∧ t) := by
  refine ⟨by decide, ?_⟩
  unfold sign at *
  grind

theorem settled (i t x : Prop) (h : sign «rabbi-yochanan-b-napacha» i t x) (y : ¬t) : (participant «rabbi-assi» = true ∧
     participant «rav-zera» = true ∧
     participant «eli» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((x ↔ ¬i) ∧ ¬sign «rabbi-yochanan-b-napacha» i t (¬x)) := by
  refine ⟨by decide, ?_⟩
  unfold sign at *
  by_cases i <;> grind

end Talmud.TemporaryDeparture
