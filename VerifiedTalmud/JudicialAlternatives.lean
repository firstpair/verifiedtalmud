import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.JudicialAlternatives
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 4:1:2.
MODELING: Model only the two positive directions in the closing judicial guidance. The identities behind the individual proof texts are unspecified. -/

def guidance (clear : Prop) (investigate : Prop) (equity : Prop) := (clear → investigate) ∧ (¬clear → equity)

def attribution2 : List String := ["הלכה:", "אֶחָד", "דִּינֵי", "מָמוֹנוֹת", "כול׳.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "בִּשְׁבִיל", "לָחוּס", "עַל", "מָמוֹן", "יִשְׂרָאֵל", "אָמְרוּ.", "הֵיאַךְ", "אַתָּה", "יוֹדֵעַ", "שֶׁזֶּה", "חַיָיב", "לָזֶה.", "רִבִּי", "חִיָיה", "בַּר", "בָּא", "בְעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "הֵיךְ", "עָבְדִין", "עוֹבְדָא.", "אָמַר", "לֵיהּ.", "כְּרִבִּי", "יוֹחָנָן.", "דְּרִבִּי", "יוֹחָנָן", "אָמַר.", "בִּשְׁבִיל", "לָחוּס", "עַל", "מָמוֹן", "יִשְׂרָאֵל", "אָמְרוּ.", "הֵיאַךְ", "אַתָּה", "יוֹדֵעַ", "שֶׁזֶּה", "חַיָיב", "לָזֶה.", "זְעִיר", "בַּר", "חִינְנָא", "בְשֵׁם", "רִבִּי", "חֲנִינָה", "וְרַב", "יְהוּדָה.", "חַד", "אָמַר.", "וְדָרַשְׁתָּ", "וְחָקַרְתָּ", "וְשָׁאַלְתָּ", "הֵיטֵב.", "וְחַד", "אָמַר.", "צֶדֶק", "צֶדֶק", "תִּרְדּוֹף.", "הָא", "כֵיצַד.", "אִם", "אַתְּ", "רוֹאֶה", "הַדִּין", "שֶׁיּוֹצֵא", "לַאֲמִיתוֹ", "חָקְרֵיהוּ", "וְאִם", "לָאו", "צַדְּקֵיהוּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution2.drop 5).take 4 = ["אָמַר", "רִבִּי", "יוֹחָנָן.", "בִּשְׁבִיל"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution2.drop 20).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution2.drop 54).take 2 = ["רִבִּי", "חֲנִינָה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution2.drop 56).take 2 = ["וְרַב", "יְהוּדָה."]) else
  false

theorem minimumResponse (clear : Prop) (investigate : Prop) (equity : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    (guidance clear investigate equity → investigate ∨ equity) := by
  refine ⟨by decide, ?_⟩
  unfold guidance at *
  grind

theorem certaintyDiagnostic (clear : Prop) (investigate : Prop) (equity : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    (guidance clear investigate equity → ¬(investigate ∧ equity) → (clear ↔ investigate)) := by
  refine ⟨by decide, ?_⟩
  unfold guidance at *
  grind

end Talmud.JudicialAlternatives
