import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SilenceOnLeaving
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 3:1:16–17.
MODELING: Yose's silence addresses both those leaving and those staying. Compare the separate question about a withheld answer, testing two candidate motives without resolving either. -/

def silence (departure : Prop) (rebuke : Prop) := ((departure → ¬rebuke) ∧ (¬departure → ¬rebuke))

def possibilities (teaching : Prop) (pride : Prop) := teaching ∨ pride

def attribution16 : List String := ["מַהוּ", "שֶׁיִּטָּמֵא", "כֹהֵן", "לִכְבוֹד", "תּוֹרָה.", "רִבִּי", "יוֹסֵי", "הֲוָה", "יָתִיב", "מַתְנֵי", "וְאָעַל", "מִיתָא.", "מִן", "דְּנָפִיק", "לֵיהּ", "לֹא", "אָמַר", "לֵיהּ", "כְּלוּם.", "וּמָן", "דְּיָתִיב", "לֵיהּ", "לֹא", "אָמַר", "לֵיהּ", "כְּלוּם."]
def attribution17 : List String := ["רִבִּי", "נְחוּמְיָה", "בְּרֵיהּ", "דְּרִבִּי", "חִיָיא", "בַּר", "אַבָּא", "אָמַר", "אַבָּא", "לֹא", "הָיָה", "עָבוֹר", "תְּחוֹת", "כִּפְתָּה", "דְקֵיסַרִין.", "רִבִּי", "אַמִּי", "רִבִּי", "חִזְקִיָּה", "וְרִבִּי", "כֹהֵן", "וְרִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "הֲווּ", "מְטַיְּילִין", "בְּאִילֵּין", "פְּלָטיוּתָא", "דְצִיפּוֹרִי.", "הִגִּיעוּ", "לְכִיפָּה", "וּפִירֵשׁ", "רִבִּי", "כֹהֵן.", "הִגִּיעוּ", "לְמָקוֹם", "טַהֲרָה", "וְחָזַר", "אֶצְלָן.", "אָמַר", "לוֹן", "בְּמַה", "עַסְּקִין.", "אָמַר", "רִבִּי", "חִזְקִיָּה", "לְרִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "לֹא", "תֵימוֹר", "לֵיהּ", "כְּלוּם.", "אִין", "מִשּׁוּם", "דְּבָאִישׁ", "לֵיהּ", "דְּפָרַשׁ", "שֶׁמִּטָּמֵא", "לְתַלְמוּד", "תּוֹרָה", "לָא", "יָדְעִין.", "וְאִין", "מִשּׁוּם", "דַּהֲוָה", "[גּוּיְיסָן]", "לָא", "יָדְעִין."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution16.drop 5).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «nehemiah-son-of-hiyya-bar-abba» then decide ((attribution17.drop 0).take 3 = ["רִבִּי", "נְחוּמְיָה", "בְּרֵיהּ"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution17.drop 3).take 4 = ["דְּרִבִּי", "חִיָיא", "בַּר", "אַבָּא"]) else
  if p = «rabbi-ammi» then decide ((attribution17.drop 15).take 2 = ["רִבִּי", "אַמִּי"]) else
  if p = «rabbi-hizkiyah» then decide ((attribution17.drop 17).take 4 = ["רִבִּי", "חִזְקִיָּה", "וְרִבִּי", "כֹהֵן"]) else
  if p = «rabbi-kohen» then decide ((attribution17.drop 32).take 3 = ["וּפִירֵשׁ", "רִבִּי", "כֹהֵן."]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution17.drop 21).take 4 = ["וְרִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  false

theorem neitherActionRecoverable (departure : Prop) (rebuke : Prop) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «nehemiah-son-of-hiyya-bar-abba» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rabbi-kohen» = true ∧
     participant «rabbi-yaakov-b-acha» = true) ∧
    (silence departure rebuke → silence True rebuke ∧ silence False rebuke ∧ ¬rebuke) := by
  refine ⟨by decide, ?_⟩
  unfold silence at *
  grind

theorem eliminationNeedsEvidence (departure : Prop) (rebuke : Prop) (teaching : Prop) (pride : Prop) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «nehemiah-son-of-hiyya-bar-abba» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rabbi-kohen» = true ∧
     participant «rabbi-yaakov-b-acha» = true) ∧
    (silence departure rebuke → (possibilities True False ∧ possibilities False True) ∧ (possibilities teaching pride → ¬teaching → pride)) := by
  refine ⟨by decide, ?_⟩
  unfold silence possibilities at *
  grind

end Talmud.SilenceOnLeaving
