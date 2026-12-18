import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 2:1:3. Rabbi Akiva challenges Rabbi Eliezer with flour found on entry and a later objection invokes earlier title.
MODEL: Use growth before entry, liability now and absence of retroactive inheritance to test the proposed counterexample to permanent exemption. Keep acceptance of the reply open.
-/
namespace Talmud.FlourRetroactiveTitle
open Catalog

def test (v w : Person) (b l r : Prop) := v=«rabbi-akiva» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ (b ∧ l ∧ ¬r)

def attribution3 : List String := ["מָה", "מְקַיֵים", "רִבִּי", "אֱלִיעֶזֶר", "טַעֲמָא", "דְּרִבִּי", "עֲקִיבָה", "אֶל", "הָאָרֶץ", "אֲשֶׁר", "אֲנִי", "מֵבִיא", "אֶתְכֶם", "שָׁמָּה.", "חֲבֵרַיָיא", "בְשֵׁם", "רִבִּי", "לָעְזָר", "רִבִּי", "בָּא", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "כָּךְ", "מֵשִׁיב", "רִבִּי", "עֲקִיבָה", "אֶת", "רִבִּי", "לִיעֶזֶר", "אֵין", "אַתְּ", "מוֹדֵי", "לִי", "בְּשָׁעָה", "שֶׁנִּכְנְסוּ", "יִשְׂרָאֵל", "לָאָרֶץ", "וּמָצְאוּ", "קְמָחִין", "וּסְלָתוֹת", "שֶׁהֵן", "חַיָיבִין", "בְּחַלָּה.", "וְלָאו", "גִּידּוּלֵי", "פְטוֹר", "הֵן", "וְהוּא", "מְקַבֵּל", "מִינֵיהּ.", "אָמַר", "רִבִּי", "יוֹסֵי", "תְּמִיהָנִי", "אֵיךְ", "רִבִּי", "עֲקִיבָה", "מוֹתִיב", "אֶת", "רִבִּי", "לִיעֶזֶר", "וְהוּא", "מְקַבֵּל", "מִינֵּיהּ.", "תַּמָּן", "עַד", "שֶׁלֹּא", "נִכְנְסוּ", "לָהּ", "לְמַפְרֵיעָה", "יָרְשׁוּ", "דְּאָמַר", "רִבִּי", "הוּנָא", "בְשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "לְזַרְעֲךָ", "אֵתֶּן", "אֶין", "כְּתִיב", "כָּאן", "אֶלָּא", "לְזַרְעֲךָ", "נָתַתִּי", "כְּבָר", "נָתַתִּי."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution3.drop 14).take 4 = ["חֲבֵרַיָיא", "בְשֵׁם", "רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-abba» then decide ((attribution3.drop 18).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution3.drop 23).take 2 = ["רִבִּי", "הִילָא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution3.drop 26).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution3.drop 59).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «rav-huna» then decide ((attribution3.drop 80).take 2 = ["רִבִּי", "הוּנָא"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((attribution3.drop 83).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן"]) else
  false

theorem criterion (b l : Prop) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rav-huna» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true) ∧
    (test «rabbi-akiva» «rabbi-eliezer-b-hyrcanus» b l False ∧ ¬test «rabbi-akiva» «rabbi-eliezer-b-hyrcanus» b l True ↔ b ∧ l) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-akiva»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (b l r : Prop) (h : test «rabbi-akiva» «rabbi-eliezer-b-hyrcanus» b l r) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rav-huna» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true) ∧
    (¬(b ∧ ¬r → ¬l) ∧ ¬test «rabbi-akiva» «rabbi-eliezer-b-hyrcanus» b l (¬r)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-akiva»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.FlourRetroactiveTitle
