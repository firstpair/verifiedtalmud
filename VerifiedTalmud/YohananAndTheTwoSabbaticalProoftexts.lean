import VerifiedTalmud.Catalog
/-! 7:5:7. The six-year formulation supports Rabbi Yoḥanan and his question about plowing. The negative formulation supports Rabbi Elazar and the earlier periods. Matching the attributed teacher identifies the matching question. If the verse changes while its interpretation is kept aligned with its attributed teacher, the question must change as well. The result concerns the structure of the argument, not a decision on liability. -/
namespace Talmud.YohananAndTheTwoSabbaticalProoftexts
open Catalog

def words : List String := ["יְהוּ", "לוֹקִין", "עַל", "הַתּוֹסֶפֶת.", "רִבִּי", "יוֹחָנָן", "פָּתַר", "מַתְנִיתָא", "יָכוֹל", "יְהוּ", "לוֹקִין", "עַל", "יְדֵי", "חֲרִישָׁה", "בשְּׂבִיעִית.", "הֲרֵי", "רִבִּי", "לָעְזָר", "פָּתַר", "מַתְנִיתָא", "יָכוֹל", "יְהוּ", "לוֹקִים", "עַל", "אִיסּוּר", "שְׁנֵי", "פְרָקִים", "הָרִאשׁוֹנִים.", "אִית", "תַּנָּיֵי", "תַנֵּי", "וְשֵׁשׁ", "שָׁנִים", "תִּזְרַע", "שָׂדֶךָ", "וְשֵׁשׁ", "שָׁנִים", "תִּזְמֹר", "כַּרְמֶךָ.", "וְאִית", "תַּנָּיֵי", "תַנֵּי", "שָׂדְךָ", "לֹא", "תִזְרָע", "וגו׳.", "מָאן", "דָּמַר", "שֵׁשׁ", "שָׁנִים", "מְסַיֵיעַ", "לְרִבִּי", "יוֹחָנָן.", "וּמָאן", "דָּמַר", "שָׂדְךָ", "לֹא", "תִזְרָע", "מְסַיֵיעַ", "לְרִבִּי", "לָעְזָר."]

def support (six : Bool) : Person := if six then «rabbi-yochanan-b-napacha» else «rabbi-elazar-b-pedat»
def issue (plowing : Bool) : Person := if plowing then «rabbi-yochanan-b-napacha» else «rabbi-elazar-b-pedat»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 16).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 2 = ["חֲרִישָׁה", "בשְּׂבִיעִית."] ∧
     (words.drop 24).take 4 = ["אִיסּוּר", "שְׁנֵי", "פְרָקִים", "הָרִאשׁוֹנִים."] ∧
     (words.drop 46).take 7 = ["מָאן", "דָּמַר", "שֵׁשׁ", "שָׁנִים", "מְסַיֵיעַ", "לְרִבִּי", "יוֹחָנָן."] ∧
     (words.drop 53).take 8 = ["וּמָאן", "דָּמַר", "שָׂדְךָ", "לֹא", "תִזְרָע", "מְסַיֵיעַ", "לְרִבִּי", "לָעְזָר."]) ∧
    (support s = issue p ↔ s = p) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (s p q : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 31).take 4 = ["וְשֵׁשׁ", "שָׁנִים", "תִּזְרַע", "שָׂדֶךָ"] ∧
     (words.drop 42).take 4 = ["שָׂדְךָ", "לֹא", "תִזְרָע", "וגו׳."]) ∧
    (support s = issue p → support (!s) = issue q → q = !p) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> cases q <;> decide

end Talmud.YohananAndTheTwoSabbaticalProoftexts
