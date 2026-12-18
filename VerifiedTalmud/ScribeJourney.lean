import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ScribeJourney
open Catalog
set_option autoImplicit false

/- Locations are abstract labels. Model only the stated destination
   condition for the two scribes, without identifying the place. -/
def episode (sender scribe : Person) (origin destination appointed : Nat) :=
  sender = «king-solomon» ∧ scribe = «elihoref» ∧
  origin ≠ appointed ∧ destination = appointed

def attribution14 : List String := ["רִבִּי", "יוֹנָה", "בְּשֵׁם", "רִבִּי", "חָמָא", "בַּר", "חֲנִינָא.", "רִיגְלוֹי", "דְבַר", "נַשׁ", "אִינּוּן", "מוֹבְלִין", "יָתֵיהּ", "כָּל", "הֶן", "דְּמִיתְבְּעֵי.", "כְּתִיב", "וַיֹּאמֶר", "יי", "מִי", "יְפַתֶּה", "אֶת", "אַחְאָב", "וְיַעַל", "וְיִפֹּל", "בְּרָמוֹת", "גִּלְעַד.", "וְיָמֹת", "בְּתוֹךְ", "בֵּיתוֹ", "לֹא", "תַמָּן.", "אֱלִיחוֹרֶף", "וַאֲחִיָּיה", "תְּרֵין", "אֵיסֶקְרֵיטוֹרֵי", "דִשְׁלֹמֹה.", "חָמָא", "מַלְאַךְ", "מוֹתָא", "מִסְתַּכֵּל", "בּוֹן", "וַחֲרוּק", "בְּשִׁינָּיו.", "אֲמַר", "מִילָּה", "וִיהָבוּן", "בְּחַלָּלָה.", "אֲזַל", "וּנְסַבְּהוֹן", "מִן", "תַּמָּן.", "אֲתָא", "גָּחִיךְ", "קָם", "לֵיהּ", "קִיבְּלֵיהּ.", "אֲמַר", "לֵיהּ.", "הַהִיא", "שַׁעֲתָא", "הֲוָות", "אִחְרוֹק", "בְּשִׁינּוֹי.", "וּכְדוֹן", "אַתְּ", "גָחִיךְ.", "אָמַר", "לֵיהּ.", "אֲמַר", "לִי", "רַחֲמָנָא", "דִּנְסַב", "לֶאֱלִיחוֹרֶף", "נַאֲחִיָּה", "מִן", "גַּוא", "חֲלָלָה.", "וְאָמְרִית.", "מָאן", "יְהָב", "לִי", "אִלֵּין", "לְהוֹן", "דְּשַׁלְּחִית", "מִינְסְבִינִין", "וִיהַב", "בְּלִיבָּךְ", "לְמֵיעֲבַד", "כֵּן", "בְּגִין", "דְּנַעֲבִיד", "שְׁלִיחוּת.", "אֲזִל", "וְאִיטְפַּל", "בְּהוֹן", "מִן", "תַּמָּן.", "תְּרֵין", "בְּנוֹי", "דְּרִבִּי", "רְאוּבֶן", "בַּר", "אִיסְטְרוֹבִילִיָא", "תַּלְמִידוֹי", "דְּרִבִּי.", "חָמָא", "מַלְאָךְ", "מוֹתָא", "מִסְתַּכֵּל", "בּוֹן", "וַחֲרִיק", "בְּשִׁינּוֹי.", "אֲמַר.", "נִיגְלִינוֹן", "לִדְרוֹמָא.", "שֶׁמָּא", "שֶׁהַגָּלוּת", "מְכַפֶּרֶת.", "אֲזַל", "וְנַסְתּוּן", "מִתַּמָּן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((attribution14.drop 0).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((attribution14.drop 3).take 4 = ["רִבִּי", "חָמָא", "בַּר", "חֲנִינָא."]) else
  if p = «ahab» then decide ((attribution14.drop 22).take 1 = ["אַחְאָב"]) else
  if p = «ahijah-son-of-shisha» then decide ((attribution14.drop 33).take 1 = ["וַאֲחִיָּיה"]) else
  if p = «angel-of-death» then decide ((attribution14.drop 37).take 6 = ["חָמָא", "מַלְאַךְ", "מוֹתָא", "מִסְתַּכֵּל", "בּוֹן", "וַחֲרוּק"]) else
  if p = «rabbi-reuven-b-itztrobeli» then decide ((attribution14.drop 100).take 4 = ["דְּרִבִּי", "רְאוּבֶן", "בַּר", "אִיסְטְרוֹבִילִיָא"]) else
  if p = «rabi» then decide ((attribution14.drop 104).take 2 = ["תַּלְמִידוֹי", "דְּרִבִּי."]) else
  false

theorem relocation (o d a : Nat) (h : episode «king-solomon» «elihoref» o d a) :
    (participant «rabbi-yonah» = true ∧
     participant «rabbi-hama-b-r-hanina» = true ∧
     participant «ahab» = true ∧
     participant «ahijah-son-of-shisha» = true ∧
     participant «angel-of-death» = true ∧
     participant «rabbi-reuven-b-itztrobeli» = true ∧
     participant «rabi» = true) ∧
    (o ≠ d ∧ ∀ x, episode «king-solomon» «elihoref» o x a → x = d) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨_,_,hne,rfl⟩ := h
  exact ⟨hne,fun _ k => k.2.2.2⟩

theorem cannot_tell (o d : Nat) (h : o ≠ d) :
    (participant «rabbi-yonah» = true ∧
     participant «rabbi-hama-b-r-hanina» = true ∧
     participant «ahab» = true ∧
     participant «ahijah-son-of-shisha» = true ∧
     participant «angel-of-death» = true ∧
     participant «rabbi-reuven-b-itztrobeli» = true ∧
     participant «rabi» = true) ∧
    ((∃ a, episode «king-solomon» «elihoref» o d a) ∧
    (∃ a, a ≠ o ∧ a ≠ d ∧ ¬episode «king-solomon» «elihoref» o d a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨⟨d,rfl,rfl,h,rfl⟩,o+d+1,by omega,by omega,?_⟩
  intro e
  have := e.2.2.2
  omega

theorem common_destination (o d a b : Nat)
    (h : episode «king-solomon» «elihoref» o d a) :
    (participant «rabbi-yonah» = true ∧
     participant «rabbi-hama-b-r-hanina» = true ∧
     participant «ahab» = true ∧
     participant «ahijah-son-of-shisha» = true ∧
     participant «angel-of-death» = true ∧
     participant «rabbi-reuven-b-itztrobeli» = true ∧
     participant «rabi» = true) ∧
    (d = b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  rw [h.2.2.2]

end Talmud.ScribeJourney
