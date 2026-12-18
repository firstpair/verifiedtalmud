import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StudyMotive
open Catalog
set_option autoImplicit false

/-! SOURCE distinguish the recipient's two attributes from
the stated motive. MODEL candidates who share one attribute. -/
def facts (priest learns : Person → Prop) :=
  priest «rabbi-acha-b-ulla» ∧ learns «rabbi-acha-b-ulla»
def reason (giver : Person) (priestBasis studyBasis : Prop) :=
  giver = «rabbi-yonah» ∧ ¬priestBasis ∧ studyBasis

def attribution7 : List String := ["רִבִּי", "יוֹנָה", "יְהַב", "מַעְשְׂרוֹי", "לְרִבִּי", "אָחָא", "בַּר", "עוּלָּא", "לֹא", "מִשׁוּם", "דַּהֲוָה", "כֹהֵן", "אֶלָּא", "מִשׁוּם", "דַּהֲוָה", "לָעֵי", "בְּאוֹרַיְיתָא.", "מַה", "טָעֲמָא", "וַיֹּאמֶר", "לָעָם", "לְיוֹשְׁבֵי", "יְרוּשָׁלֵם", "לָתֵת", "מְנָת", "הַכֹּהֲנִים", "וְהַלְוִיִּם", "לְמַעַן", "יֶחֶזְקוּ", "בְּתוֹרַת", "יי.", "רִבִּי", "הוּנָא", "לָא", "נְסַב", "מַעֲשֵׂר", "רִבִּי", "אָחָא", "לָא", "נְסַב", "מַעֲשֵׂר.", "רִבִּי", "חִיָיה", "בַּר", "בָּא", "הוֹרֵי", "עַל", "גַּרְמֵיהּ", "לָצֵאת", "לְחוּץ", "לָאָרֶץ", "בְּגִין", "דְּלָא", "מֵיסַב", "מַעֲשֵׂר.", "שָׁאַל", "בַּר", "נַשׁ", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "שָׁאַל", "לְרִבִּי", "יוֹנָתָן", "מַהוּ", "דִּנְסַב.", "אָמַר", "לֹו", "סַב", "וּמַה", "דְנָפַל", "לְשִׁבְטָךְ", "נָפַל", "לָךְ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((attribution7.drop 0).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «hezekiah» then decide ((attribution7.drop 19).take 4 = ["וַיֹּאמֶר", "לָעָם", "לְיוֹשְׁבֵי", "יְרוּשָׁלֵם"]) else
  if p = «rav-huna» then decide ((attribution7.drop 31).take 2 = ["רִבִּי", "הוּנָא"]) else
  if p = «rav-aha» then decide ((attribution7.drop 36).take 4 = ["רִבִּי", "אָחָא", "לָא", "נְסַב"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution7.drop 41).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((attribution7.drop 58).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן"]) else
  if p = «rabbi-yonatan-reported-by-shmuel-bar-nahmani» then decide ((attribution7.drop 63).take 2 = ["לְרִבִּי", "יוֹנָתָן"]) else
  false

theorem recipient_alone (p s : Person → Prop) (h : facts p s) :
    (participant «rabbi-yonah» = true ∧
     participant «hezekiah» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true) ∧
    ((p «rabbi-acha-b-ulla» ↔ s «rabbi-acha-b-ulla») ∧
    ¬reason «rabbi-yonah» (p «rabbi-acha-b-ulla») (s «rabbi-acha-b-ulla»)) := by
  refine ⟨by decide, ?_⟩
  simp [reason,h.1,h.2]

theorem distinct_predictions (other : Person) (h : other ≠ «rabbi-acha-b-ulla») :
    (participant «rabbi-yonah» = true ∧
     participant «hezekiah» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true) ∧
    (∃ p s : Person → Prop, facts p s ∧ p other ∧ ¬s other) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun _ => True,fun x => x = «rabbi-acha-b-ulla»,⟨trivial,rfl⟩,trivial,h⟩

theorem motive_adds_information (p s : Person → Prop) (h : facts p s) :
    (participant «rabbi-yonah» = true ∧
     participant «hezekiah» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true) ∧
    (∃ a b, reason «rabbi-yonah» a b ∧ (a ↔ ¬p «rabbi-acha-b-ulla») ∧
      (b ↔ s «rabbi-acha-b-ulla»)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨False,True,by simp [reason,h.1,h.2]⟩

end Talmud.StudyMotive
