import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SheviitReversal
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 9:1:8.
MODELING: Focus on the reported residue dispute and the question about reversing it for the egg. The comparison is an added premise, not an independent report. Leave the unqualified Ḥanina without a biographical assignment. -/

inductive Residue where | wick | fire | oil
def report (p : Person) (may : Residue → Prop) :=
  (p = «rav» ∧ ∀ x, ¬ may x) ∨ (p = «rabbi-yochanan-b-napacha» ∧ ∀ x, may x)
def compareEgg (may : Residue → Prop) (egg : Prop) := ∀ x, may x ↔ egg

def attribution8 : List String := ["רִבִּי", "אַבָּא", "בַּר", "זְמִינָא", "בְשֵׁם", "רִבִּי", "יַצְחָק", "מִן", "קוֹמוֹי", "אִילֵּין", "תַּרְתֵּין", "מִילַּיָיא", "נְחַת", "לֵיהּ", "רִבִּי", "יוֹחָנָן", "מִצִּיפּוֹרִין", "לְטִיבֵּרִיָּא.", "אָמַר", "מַה", "אֲתִיתוֹן", "לִי", "הָדֵין", "דַּיָינָא", "סַבָּא", "דְּאִי", "אֲנָא", "שָׁרֵי", "וְהוּא", "אָסַר", "אֲנָא", "אָסַר", "וְהוּא", "שָׁרֵי.", "אָמַר", "רִבִּי", "וָוא", "אֲתָא", "עוֹבְדָּא", "קוֹמֵי", "רִבִּי", "יָסָא", "וּבְעָא", "מֵיעֲבָד", "כְּרִבִּי", "יוֹחָנָן", "כַּד", "שָמַע", "דְּרַב", "וְרִבִּי", "חֲנִינָא", "מִתְפַּלְּגִין", "שְׁרַע", "מִינֵּהּ.", "דְּאִיתְפַּלְּגוּן", "שְׁיֵרֵי", "פְתִילָה", "שְׁיֵרֵי", "מְדוּרָה", "שְׁיֵרֵי", "שֶׁמֶן", "שֶׁכָּבוּ", "בְשַׁבָּת", "מַהוּ", "לְהַדְלִיקָן", "בְּיוֹם", "טוֹב.", "רַב", "וְרִבִּי", "חֲנִינָה", "תְּרֵיהוֹן", "אָמְרִין", "אָסוּר.", "וְרִבִּי", "יוֹחָנָן", "אָמַר", "מוּתָּר.", "אָמַר", "רִבִּי", "יוּדָן", "קוֹמֵי", "רִבִּי", "מָנָא", "מַפְכָּא", "לָהּ", "גַּבֵּי", "בֵּיצָה", "אָמַר", "לֵיהּ", "מִן", "מָה", "דַאֲנָן", "חָמֵיי", "רַבָּנִין", "מְדַמֵּיי", "לָהּ", "הָדָא", "אָמְרָה", "הִיא", "הָדָא", "הִיא", "הָדָא."]

def participant (p : Person) : Bool :=
  if p = «rebbi-abba-b-zamina» then decide ((attribution8.drop 0).take 4 = ["רִבִּי", "אַבָּא", "בַּר", "זְמִינָא"]) else
  if p = «rabbi-yitzhak» then decide ((attribution8.drop 5).take 2 = ["רִבִּי", "יַצְחָק"]) else
  if p = «rabbi-abba» then decide ((attribution8.drop 35).take 2 = ["רִבִּי", "וָוא"]) else
  if p = «rabbi-assi» then decide ((attribution8.drop 40).take 2 = ["רִבִּי", "יָסָא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution8.drop 68).take 2 = ["וְרִבִּי", "חֲנִינָה"]) else
  if p = «rabbi-yudan» then decide ((attribution8.drop 78).take 2 = ["רִבִּי", "יוּדָן"]) else
  if p = «mana-wick-and-egg» then decide ((attribution8.drop 81).take 2 = ["רִבִּי", "מָנָא"]) else
  false

theorem disagree {a b : Residue → Prop} (r : report «rav» a)
    (j : report «rabbi-yochanan-b-napacha» b) : (participant «rebbi-abba-b-zamina» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «mana-wick-and-egg» = true) ∧
    (∀ x, ¬ a x ∧ b x) := by
  refine ⟨by decide, ?_⟩
  have e : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [report,e,Ne.symm e] at r j
  exact fun x => ⟨r x,j x⟩

theorem stable {a b : Residue → Prop} {e f : Prop} (r : report «rav» a)
    (j : report «rabbi-yochanan-b-napacha» b) (h : compareEgg a e) (k : compareEgg b f) :
    (participant «rebbi-abba-b-zamina» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «mana-wick-and-egg» = true) ∧
    (¬ e ∧ f) := by
  refine ⟨by decide, ?_⟩
  have c := (disagree r j).2 .wick
  exact ⟨fun yes => c.1 ((h .wick).mpr yes),(k .wick).mp c.2⟩

theorem reversal {a b : Residue → Prop} (r : report «rav» a)
    (j : report «rabbi-yochanan-b-napacha» b) :
    (participant «rebbi-abba-b-zamina» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «mana-wick-and-egg» = true) ∧
    (¬ compareEgg a True ∧ ¬ compareEgg b False) := by
  refine ⟨by decide, ?_⟩
  have c := (disagree r j).2 .oil
  exact ⟨fun h => c.1 ((h .oil).mpr trivial),fun k => (k .oil).mp c.2⟩

end Talmud.SheviitReversal
