import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 5:3:5. Joshua ben Levi cites twenty-four references calling priests Levites against exclusion by terminology.
MODEL: Compare the count of relevant readings with a hypothetical filter removing disputed examples. Only test whether any lexical counterexample survives.
-/
namespace Talmud.PriestLeviCountercase
open Catalog

def test (v : Person) (discarded surviving : Nat) := v=«rabbi-yehoshua-b-levi» ∧ discarded+surviving=24

def attribution5 : List String := ["בַּשָּׁנָה", "הַהִיא", "אַתְּ", "מוֹצִיאוֹ", "מִן", "הַטָּמֵא", "[עַל]", "הַטָּהוֹר", "וְאֵין", "אַתְּ", "מוֹצִיאוֹ", "בִּשְׁאָר", "כָּל", "הַשָּׁנִים", "מִן", "הַטָּמֵא", "עַל", "הַטָּהוֹר.", "אָמַר", "רִבִּי", "לָעְזָר", "כֵּינִי", "מַתְנִיתָא", "בַּשָּׁנָה", "הַהִיא", "אַתְּ", "מוֹצִיאוֹ", "מִמְּקוֹם", "טוּמְאָה", "לִמְקוֹם", "טָהֳרָה.", "וְאֵין", "אַתְּ", "מוֹצִיאוֹ", "בִּשְׁאָר", "כָּל", "הַשָּׁנִים", "מִמְּקוֹם", "טוּמְאָה", "לִמְקוֹם", "טָהֳרָה.", "אַתְיָיא", "דְּרִבִּי", "לָעְזָר", "כְּמָאן", "דְּאָמַר", "אֵין", "מוֹצִיאִין", "מַעֲשֵׂר", "לִכְהוּנָה.", "בְּיוֹמוֹי", "דְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "בִּיקְשׁוּ", "לְהִימָּנוֹת", "שֶׁלֹֹּא", "לִיתֵּן", "מַעֲשֵׂר", "לִכְהוּנָה.", "אָּמְרִין", "מָאן", "יֵיעוֹל", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "דְּהוּא", "מְסַיּיֵעַ", "לְלִיוָאֵי.", "עָאֵל", "וְסִיֵיעַ", "לְכֹהֲנֵי", "אָמַר", "בְּעֶשְׂרִים", "וְאַרְבַּע", "מְקוֹמוֹת", "נִקְרְאוּ", "הַכֹּהֲנִים", "לְוִיִים", "וְזֶה", "אֶחָד", "מֵהֶן", "וְהַכֹּהֲנִים", "הַלְוִיִּם", "בְּנֵי", "צָדוֹק."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution5.drop 18).take 3 = ["אָמַר", "רִבִּי", "לָעְזָר"]) else
  if p = «zadok-the-priest» then decide ((attribution5.drop 86).take 2 = ["בְּנֵי", "צָדוֹק."]) else
  false

theorem criterion (d s : Nat) (h : test «rabbi-yehoshua-b-levi» d s) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «zadok-the-priest» = true) ∧
    (s≥1 ↔ d≤23) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (d s : Nat) (h : test «rabbi-yehoshua-b-levi» d s) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «zadok-the-priest» = true) ∧
    (s>d ↔ d<12) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.PriestLeviCountercase
