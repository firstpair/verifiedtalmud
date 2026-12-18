import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ExilePurpose
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 12:3:9.
MODELING: Use the answer to Lakish about exile for learning versus teaching. Isolate only the claimed merit from travel for instruction of others. -/

def challenge (p : Person) (traveled : Prop) (credit : Prop) := p=«rabbi-shimon-b-lakish» ∧ (traveled → credit)

def reply (traveled : Prop) (teaching : Prop) (credit : Prop) := credit ↔ traveled ∧ teaching

def attribution9 : List String := ["דְּרִבִּי", "יָסָא", "צָם", "תְּמָנֵיי", "צוֹמִין", "לְ[מֵ]חְמֵיי", "רִבִּי", "חִיָיה", "רַבָּה.", "וּבְסוֹפָא", "חָמָא", "דוֹרְגִין", "דִידֵיהּ", "וּכְהַן", "גָנֵי", "גַבּוֹי.", "וּכְאָן", "תֵּימַר.", "הֲוָה", "רִבִּי", "יָסָא", "בַּר", "נַשׁ", "זְעִירָא.", "חַד", "גַּדְּלַיי", "אֲתַא", "לְקַמֵּיהּ", "דְּרִבִּי", "יוֹחָנָן.", "אֲמַר", "לֵיהּ.", "חֲמִית", "בְּחֵילְמִי", "דִּרְקִיעָא", "נְפַל", "וְחַד", "מִן", "תַּלְמִידָךְ", "סְמִיךְ", "לֵיהּ.", "אֲמַר", "לֵיהּ.", "חַכִּים", "אַתְּ", "לֵיהּ.", "אֲמַר", "לֵיהּ.", "מִן", "אֲנָא", "חֲמִי", "לֵיהּ", "אֲנָא", "חַכַּם", "לֵיהּ.", "וַעֲבַר", "כָּל", "תַּלְמִידוֹי", "קוֹמוֹי", "וְחַכַּם", "לְרִבִּי", "יָסָה.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "צָם", "תְּלַת", "מָאתָן", "צוֹמִין", "לְמֵיחְמֵי", "רִבִּי", "חִיָיה", "רוֹבָה", "וְלָא", "חָמְתֵיהּ.", "וּבְסֵיפָא", "שְׁרֵי", "מִצְטָעֵר.", "אֲמַר.", "מַה", "הֲוָה", "לָעֵי", "בְאוֹרָיְתָא", "סַגִּין", "מִינַּיי.", "אָמְרִין", "לֵיהּ.", "רִיבֵּץ", "תּוֹרָה", "בְיִשְׂרָאֵל", "יוֹתֵר", "מִמָּךְ.", "וְלֹא", "עוֹד", "אֶלָּא", "דַהֲוָה", "גְלִי.", "אֲמַר", "לוֹן.", "וַאֲנָא", "לֹא", "הֲוִינָא", "גְלִי.", "אָמְרִין", "לֵיהּ.", "אַתְּ", "הֲוִיתָא", "גְלִי", "מֵילַף.", "וְהוּא", "הֲוָה", "גְלִי", "מַלְפָּא."]

def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((attribution9.drop 0).take 2 = ["דְּרִבִּי", "יָסָא"]) else
  if p = «rabbi-chiyya» then decide ((attribution9.drop 6).take 3 = ["רִבִּי", "חִיָיה", "רַבָּה."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution9.drop 28).take 2 = ["דְּרִבִּי", "יוֹחָנָן."]) else
  false

theorem distinction (traveled : Prop) (teaching : Prop) (credit : Prop) : (participant «rabbi-assi» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (reply traveled teaching credit → (¬challenge «rabbi-shimon-b-lakish» traveled credit ↔ traveled ∧ ¬teaching)) := by
  refine ⟨by decide, ?_⟩
  unfold challenge reply at *
  grind

theorem identifyingPurpose (traveled : Prop) (teaching : Prop) (credit : Prop) : (participant «rabbi-assi» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (reply traveled teaching credit → traveled → (credit ↔ teaching)) := by
  refine ⟨by decide, ?_⟩
  unfold reply at *
  grind

end Talmud.ExilePurpose
