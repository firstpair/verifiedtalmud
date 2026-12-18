import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6:3:2–3. The flags record a change from the owner’s instructions and the death of the animal. Rabbi Shimon ben Yakim, who gives another explanation, has no catalog entry. In the teaching that equates them, the second flag marks an owner who could have reached a settlement. -/
namespace Talmud.DonkeyHiredForTheHill
open Catalog

def paragraph2 : List String := ["הלכה:", "הַשּׂוֹכֵר", "אֶת", "הַחֲמוֹר", "כול׳.", "נִיחָא", "בָּהָר", "וְהוֹלִיכָהּ", "בַּבִּקְעָה.", "בַּבִּקְעָה", "וְהוֹלִיכָהּ", "בָּהָר.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יָקִים", "אָמַר.", "בְּשֶׁמֵּתָה", "מַחְמַת", "אֲוֵיר.", "רִבִּי", "דּוֹסִתַּי", "בֶּן", "יַנַּאי", "אָמַר", "שֶׁהִכִּישָׁהּ", "נָחָשׁ.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "רִבִּי", "מֵאִיר", "הִיא", "דְּאָמַר.", "כָּל", "הַמְשַׁנֶּה", "עַל", "דַּעַת", "בַּעַל", "הַבַּיִת", "נִקְרָא", "גַזְלָן."]
def paragraph3 : List String := ["שָׂכַר", "חֲמוֹר", "וְהִבְרִיקָה.", "דִּבְזַק.", "אוֹ", "שֶׁנַּעֲשֵׂית", "אֲנַגָּרֵיָא.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "אֲנַגָּרֵיָא", "כְמִיתָה.", "וְאִית", "תַּנָּיֵי", "תַנֵּי.", "אוֹמֵר", "לוֹ.", "הֲרֵי", "שֶׁלָּךְ", "לְפָנֶיךָ.", "מָאן", "דְתַנֵּי.", "אַנְגָּרֵיָא", "כְמִיתָה.", "בְּאוֹתוֹ", "שֶׁיָּכוֹל", "לְפַשֵּׁר.", "מָאן", "דָּמַר.", "אוֹמֵר", "לוֹ.", "הֲרֵי", "שֶׁלָּךְ", "לְפָנֶיךָ.", "בְּאוֹתוֹ", "שֶׁאֵין", "יָכוֹל", "לְפַשֵּׁר."]

def words : List String := paragraph2 ++ paragraph3
abbrev liable (deviated died : Bool) := deviated && died
abbrev mustReplace (seized canSettle : Bool) := seized && canSettle

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר."]) else
  if p = «rabbi-meir» then decide ((words.drop 30).take 4 = ["רִבִּי", "מֵאִיר", "הִיא", "דְּאָמַר."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rebbi-simeon-b-yaqim» then decide ((paragraph2.drop 12).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יָקִים"]) else
  if p = «rebbi-dositheus» then decide ((paragraph2.drop 20).take 4 = ["רִבִּי", "דּוֹסִתַּי", "בֶּן", "יַנַּאי"]) else
  false

theorem textualCase (d : Bool) :
    (participant «rebbi-simeon-b-yaqim» = true ∧
     participant «rebbi-dositheus» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 34).take 8 = ["כָּל", "הַמְשַׁנֶּה", "עַל", "דַּעַת", "בַּעַל", "הַבַּיִת", "נִקְרָא", "גַזְלָן."]) ∧
    (liable d true = true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (participant «rebbi-simeon-b-yaqim» = true ∧
     participant «rebbi-dositheus» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 66).take 3 = ["בְּאוֹתוֹ", "שֶׁיָּכוֹל", "לְפַשֵּׁר."]) ∧
    (mustReplace true c = false ↔ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DonkeyHiredForTheHill
