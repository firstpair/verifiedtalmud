import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ReliableMarker
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 5:1:6.
MODELING: Model Samuel bar Nahman's fixed-stone inference as protecting the marker's location. Assume an attached marker stays fixed and allow a detached one to move. No claim that every loose marker moves. -/

def stable (p : Person) (originalSite : Nat) (newSite : Nat) (attached : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ (attached → newSite=originalSite)

def misplaced (originalSite : Nat) (newSite : Nat) := newSite≠originalSite

def attribution6 : List String := ["מְנַיִין", "לְצִיּוּן.", "רִבִּי", "בְּרֶכְיָה", "רִבִּי", "יַעֲקֹב", "בַּר", "בַּת", "יַעֲקֹב", "בְּשֵׁם", "רִבִּי", "חוֹנִיָּה", "דִבְרַת", "חַוְורָן.", "רִבִּי", "יוֹסֵי", "אָמַר", "לָהּ", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "חֲנַנְיָה", "דִבְרַת", "חַוְורָן.", "רִבִּי", "חִזְקִיָּה", "רִבִּי", "עוּזִּיאֵל", "בְּרֵיהּ", "דְּרִבִּי", "חוֹנִיָּה", "דִבְרַת", "חַוְורָן", "בְּשֵׁם", "רִבִּי", "חוֹנִיָּה", "דִבְרַת", "חַוְורָן", "וְטָמֵא", "טָמֵא", "יִקְרָא.", "כְּדֵי", "שֶׁתְּהֵא", "הַטּוּמְאָה", "קוֹרָא", "לָהּ", "בְּפִיהָ", "וְאוֹמֶרֶת", "לָךְ.", "פְּרוֹשׁ.", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "וְעָבְרוּ", "הָעֹבְרִים", "בָּאָרֶץ", "וְרָאָה", "עֶצֶם", "אָדָם", "וּבָנָה", "אֶצְלוֹ", "צִיּוּן.", "מִיכָּן", "שְׁמְצַיְינִין", "עַל", "הָעֲצָמוֹת.", "אָדָם", "מִיכָּן", "שְׁמְצַיְינִין", "עַל", "הִשִּׁזְרָה", "וְעַל", "הַגּוּלְגּוֹלֶת.", "וּבָנָה.", "מִיכָּן", "שְׁמְצַיְינִין", "עַל", "גַּבֵּי", "אֶבֶן", "קְבוּעָה.", "אִם", "אוֹמֵר", "אַתְּ", "עַל", "תְּלוּשָׁה", "אַף", "הִיא", "הוֹלֶכֶת", "וּמְטַמָּא", "בְּמָקוֹם", "אַחֵר.", "אֶצלוֹ.", "בְּמָקוֹם", "טָהֳרָה.", "צִיּוּן.", "מִיכָּן", "לְצִיּוּן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-berekhyah» then decide ((attribution6.drop 2).take 2 = ["רִבִּי", "בְּרֶכְיָה"]) else
  if p = «rebbi-jacob-b-the-daughter-of-jacob» then decide ((attribution6.drop 4).take 5 = ["רִבִּי", "יַעֲקֹב", "בַּר", "בַּת", "יַעֲקֹב"]) else
  if p = «rebbi-onias-from-hauran» then decide ((attribution6.drop 10).take 4 = ["רִבִּי", "חוֹנִיָּה", "דִבְרַת", "חַוְורָן."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution6.drop 14).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution6.drop 18).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rebbi-hanina-from-hauran» then decide ((attribution6.drop 23).take 4 = ["רִבִּי", "חֲנַנְיָה", "דִבְרַת", "חַוְורָן."]) else
  if p = «rabbi-hizkiyah» then decide ((attribution6.drop 27).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rebbi-uziel-b-rebbi-onias-of-barat-hauran» then decide ((attribution6.drop 29).take 5 = ["רִבִּי", "עוּזִּיאֵל", "בְּרֵיהּ", "דְּרִבִּי", "חוֹנִיָּה"]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution6.drop 53).take 2 = ["רִבִּי", "הִילָא"]) else
  if p = «ezekiel» then decide ((attribution6.drop 63).take 6 = ["וְרָאָה", "עֶצֶם", "אָדָם", "וּבָנָה", "אֶצְלוֹ", "צִיּוּן."]) else
  false

theorem reverseTest (originalSite : Nat) (newSite : Nat) (attached : Prop) : (participant «rabbi-berekhyah» = true ∧
     participant «rebbi-jacob-b-the-daughter-of-jacob» = true ∧
     participant «rebbi-onias-from-hauran» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rebbi-hanina-from-hauran» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rebbi-uziel-b-rebbi-onias-of-barat-hauran» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «ezekiel» = true) ∧
    (stable «rabbi-shmuel-b-nahmani» originalSite newSite attached → misplaced originalSite newSite → ¬attached) := by
  refine ⟨by decide, ?_⟩
  unfold stable misplaced at *
  grind

theorem robustMarking (originalSite : Nat) (attached : Prop) : (participant «rabbi-berekhyah» = true ∧
     participant «rebbi-jacob-b-the-daughter-of-jacob» = true ∧
     participant «rebbi-onias-from-hauran» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rebbi-hanina-from-hauran» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rebbi-uziel-b-rebbi-onias-of-barat-hauran» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «ezekiel» = true) ∧
    ((∀ s, stable «rabbi-shmuel-b-nahmani» originalSite s attached → s=originalSite) ↔ attached) := by
  refine ⟨by decide, ?_⟩
  unfold stable
  constructor
  · intro h; specialize h (originalSite+1); grind
  · grind

end Talmud.ReliableMarker
