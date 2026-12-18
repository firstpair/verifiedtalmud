import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 2:10:8. Rabbi Yohanan confines the minor’s exception to the swarm. Rabbi Zeira proposes an immediate report.
MODEL: Restrict to the otherwise eligible flying swarm and test combined restrictions apart from retrospective adult testimony.
-/
namespace Talmud.SwarmTestimonyRestriction
open Catalog

def test (v : Person) (s i : Prop) := v=«rabbi-yochanan-b-napacha» ∧ s ∨ v=«rav-zera» ∧ s ∧ i

def attribution8 : List String := ["אֵילּוּ", "נֶאֱמָנִין", "לְהָעִיד", "בְּגוֹדְלָן", "מַה", "שֶׁרָאוּ", "בְקוֹטְנָן", "כול׳.", "אֵין", "נֶאֱמָנִין", "אֶלָּא", "בְגוֹדְלָן", "מַה", "שֶׁרָאוּ", "בְקוֹטְנָן.", "הָא", "בְקוֹטְנָן", "לֹא.", "תַּמָּן", "תַּנִּינָן.", "נֶאֱמֶנֶת", "אִשָּׁה", "אוֹ", "קָטָן", "לוֹמַר.", "מִיכָּן", "יָצָא", "נְחִל.", "מְהַלֵּךְ", "לְתוֹךְ", "שָׂדֵהוּ", "וְנוֹטֵל", "אֶת", "נְחִילוֹ.", "וָכָה", "הוּא", "אוֹמֵר", "כֵּן.", "רִבִּי", "אָחָא", "רִבִּי", "חֲנַנְיָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "לֹא", "אָמַר", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה", "אֶלָּא", "עַל", "נְחִיל", "שֶׁלַּדְּבוֹרִים", "שֶׁאֵין", "גְּזֵילוּ", "דְבַר", "תּוֹרָה.", "תַּנֵּי", "רַב", "אוֹשַׁעְיָה.", "וּבִלְבַד", "בְּמַפְרִיחַ.", "אֲבָל", "בְּשׂוֹכוֹ", "לֹא.", "רִבִּי", "זְעִירָא", "בְעָא", "קוֹמֵי", "רִבִּי", "מָנָא.", "לֹא", "מִסְתַּבְּרָא", "עַל", "אָתָרּ.", "הָא", "לְאַחַר", "זְמַן", "לֹא.", "אָמַר", "לֵיהּ.", "אַף", "אֲנָא", "סָבוּר", "כֵּן.", "וְתַנִּינָן.", "בַּמֶּה", "דְבָרִים", "אֲמוּרִים.", "שֶׁהֵעִידוּ", "בְּמַאֲמָרָן.", "אֲבָל", "יָצְאוּ", "וְחָזְרוּ", "אֲנִי", "אוֹמֵר.", "מִפְּנֵי", "יִרְאָה", "וּפִיתּוּי", "אָמְרוּ."]

def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((attribution8.drop 38).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution8.drop 40).take 2 = ["רִבִּי", "חֲנַנְיָה"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((attribution8.drop 47).take 4 = ["רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה"]) else
  if p = «rabbi-oshaya» then decide ((attribution8.drop 60).take 2 = ["רַב", "אוֹשַׁעְיָה."]) else
  if p = «mana-swarm-testimony» then decide ((attribution8.drop 71).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem criterion (s i : Prop) :
    (participant «rav-aha» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yohanan-b-berokah» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «mana-swarm-testimony» = true) ∧
    (test «rabbi-yochanan-b-napacha» s i ∧ ¬test «rav-zera» s i ↔ s ∧ ¬i) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rav-zera»] at * <;> grind

theorem boundary (s i : Prop) :
    (participant «rav-aha» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yohanan-b-berokah» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «mana-swarm-testimony» = true) ∧
    (test «rav-zera» s i ∨ test «rav-zera» s (¬i) ↔ test «rabbi-yochanan-b-napacha» s i) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rav-zera»] at * <;> grind

end Talmud.SwarmTestimonyRestriction
