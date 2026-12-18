import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 4:1:21. Rabbi and Rabbi Yohanan differ over an utterance oath in the reply to a demand for the ox.
MODEL: Compare Rabbi’s utterance liability with the proposed exemption based on a duty to appease. The flag t limits that duty to truthful statements. The contested denial is assumed false. No ruling about the relative is deduced.
-/
namespace Talmud.OxReplyClassification
open Catalog

def test (v w : Person) (d t l : Prop) := v=«rabi» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((l ↔ ¬(d ∧ ¬t)))

def attribution21 : List String := ["קָרוֹב", "מָהוּ", "שֶׁיְּהוּ", "חַיָיבִין", "עָלָיו", "מִשּׁוּם", "שְׁבוּעַת", "בִּיטּוּי.", "יָיבֹא", "כְהָדָא.", "דָּמַר", "רִבִּי", "בָּא", "בְשֵׁם", "שְׁמוּאֵל.", "שְׁבוּעָה", "שֶׁנָּתַן", "פְּלוֹנִי", "לִפְלוֹנִי", "וְנִמְצָא", "שֶׁלֹּא", "נָתַן.", "מֵאַחַר", "שֶׁאֵין", "בְּיָדוֹ", "לָבֹא", "אֵין", "בְּיָדוֹ", "לְשֶׁעָבַר.", "וּכְהָדָא.", "אֵיכָן", "שׁוֹרִי.", "אָמַר", "לוֹ.", "אֵינִי", "יוֹדֵעַ", "מָה", "אַתָּה", "סָח.", "רִבִּי", "פּוֹטֵר", "מִשּׁוּם", "שְׁבוּעַת", "הַפִּיקָּדוֹן", "וּמְחַיֵיב", "מִשּׁוּם", "שְׁבוּעַת", "בִּיטּוּי.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "מֵאַחַר", "שֶׁמִּצְוָה", "לְהַפִיסוֹ", "אֵינוֹ", "חַיָיב", "מִשּׁוּם", "שְׁבוּעַת", "בִּיטּוּי.", "עַל", "דַּעְתֵּיהּ", "דְּרַבָּנִן", "אֵין", "מְצֻוֶּה", "לְהַפִּיסוֹ.", "מְפַיְיסוֹ", "עַל", "הָאֱמֶת", "וְאֵינוֹ", "מְפַיְיסוֹ", "עַל", "הַשֶׁקֶר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution21.drop 11).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «shmuel-(amora)» then decide ((attribution21.drop 13).take 2 = ["בְשֵׁם", "שְׁמוּאֵל."]) else
  false

theorem criterion (d t : Prop) :
    (participant «rabbi-abba» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (test «rabi» «rabbi-yochanan-b-napacha» d t False ↔ d ∧ ¬t) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabi»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d l : Prop) :
    (participant «rabbi-abba» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (test «rabi» «rabbi-yochanan-b-napacha» d True l ∧ ¬test «rabi» «rabbi-yochanan-b-napacha» d False l ↔ d ∧ l) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabi»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.OxReplyClassification
