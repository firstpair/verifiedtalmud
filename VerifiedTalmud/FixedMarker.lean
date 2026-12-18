import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FixedMarker
open Catalog
set_option autoImplicit false

def mark (p : Person) (f c : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ (f ∧ c)

def attribution6 : List String := ["מְנַיִין", "לְצִיּוּן.", "רִבִּי", "בְּרֶכְיָה", "וְרִבִּי", "יַעֲקֹב", "בַּר", "בַּת", "יַעֲקֹב", "בְּשֵׁם", "רִבִּי", "חוֹנִיָיא", "דִבְרַת", "חַוְורָן.", "רִבִּי", "יוֹסֵי", "אָמַר", "לָהּ", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "חוֹנִיָּא", "דִבְרַת", "חַוְורָן.", "רִבִּי", "חִזְקִיָּה", "רִבִּי", "עוּזִּיאֵל", "בְּרֵיהּ", "דְּרִבִּי", "חוֹנִיָּה", "דִבְרַת", "חַוְורָן", "בְּשֵׁם", "רִבִּי", "חוֹנִיָיא", "דִבְרַת", "חַוְורָן", "וְטָמֵא", "טָמֵא", "יִקְרָא.", "כְּדֵי", "שֶׁתְּהֵא", "טוּמְאָה", "קוֹרָא", "לָךְ", "בְּפִיהָ", "וְהִיא", "אוֹמֶרֶת", "לָךְ.", "פְּרוֹש.", "רִבִּי", "אִילָא", "בְשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן.", "וְעָבְרוּ", "הָעוֹבְרִים", "בָּאָרֶץ", "וְרָאָה", "עֶצֶם.", "מִיכָּן", "שֶׁמְצַיְינִין", "עַל", "הָעֲצָמוֹת.", "אָדָם", "מִיכָּן", "שֶׁמְצַיְינִין", "עַל", "הַשִּׁזְרָה", "וְעַל", "הַגּוּלְגּוֹלֶת.", "וּבָנָה.", "מִיכָּן", "שֶׁמְצַיְינִין", "עַל", "אֶבֶן", "קְבוּעָה.", "אִם", "אוֹמֵר", "אַתְּ", "עַל", "גַּבֵּי", "אֶבֶן", "תְּלוּשָׁה.", "אַף", "הִיא", "הוֹלֶכֶת", "וּמְטַמָּא", "בְּמָקוֹם", "אַחֵר.", "אֶצלוֹ.", "בְּמָקוֹם", "טָהֳרָה.", "צִיּוּן.", "מִיכָּן", "לְצִיּוּן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-berekhyah» then decide ((attribution6.drop 2).take 2 = ["רִבִּי", "בְּרֶכְיָה"]) else
  if p = «rebbi-jacob-b-the-daughter-of-jacob» then decide ((attribution6.drop 4).take 5 = ["וְרִבִּי", "יַעֲקֹב", "בַּר", "בַּת", "יַעֲקֹב"]) else
  if p = «rebbi-onias-from-hauran» then decide ((attribution6.drop 23).take 4 = ["רִבִּי", "חוֹנִיָּא", "דִבְרַת", "חַוְורָן."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution6.drop 14).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution6.drop 18).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-hizkiyah» then decide ((attribution6.drop 27).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rebbi-uziel-b-rebbi-onias-of-barat-hauran» then decide ((attribution6.drop 29).take 7 = ["רִבִּי", "עוּזִּיאֵל", "בְּרֵיהּ", "דְּרִבִּי", "חוֹנִיָּה", "דִבְרַת", "חַוְורָן"]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution6.drop 54).take 2 = ["רִבִּי", "אִילָא"]) else
  false

theorem displacement (f c : Prop) (h : mark «rabbi-shmuel-b-nahmani» f c) (m : Prop) (k : m → ¬f) : (participant «rabbi-berekhyah» = true ∧
     participant «rebbi-jacob-b-the-daughter-of-jacob» = true ∧
     participant «rebbi-onias-from-hauran» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rebbi-uziel-b-rebbi-onias-of-barat-hauran» = true ∧
     participant «rabbi-ila-jerusalem» = true) ∧
    (c ∧ ¬m) := by
  refine ⟨by decide, ?_⟩
  unfold mark at *
  grind

theorem nearby (f c : Prop) (h : ¬mark «rabbi-shmuel-b-nahmani» f c) (k : f) : (participant «rabbi-berekhyah» = true ∧
     participant «rebbi-jacob-b-the-daughter-of-jacob» = true ∧
     participant «rebbi-onias-from-hauran» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rebbi-uziel-b-rebbi-onias-of-barat-hauran» = true ∧
     participant «rabbi-ila-jerusalem» = true) ∧
    (¬c ∧ mark «rabbi-shmuel-b-nahmani» f True) := by
  refine ⟨by decide, ?_⟩
  unfold mark at *
  grind

end Talmud.FixedMarker
