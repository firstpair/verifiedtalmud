import VerifiedTalmud.Catalog
/-! 1:5:1. Start with a completed reading. The second flag records whether another reading has already occurred in the additional Adar. Use other for remaining matters within this comparison only. Distinguish the two exceptions from the specific instruction about rereading. -/
namespace Talmud.ReadingAgainAfterIntercalation
open Catalog

def words : List String := ["משנה:", "קָרְאוּ", "אֶת", "הַמְּגִילָּה", "בַּאֲדָר", "הָרִאשׁוֹן", "וְנִתְעַבְּרָה", "הַשָּׁנָה", "קוֹרִין", "אוֹתָהּ", "בַּאֲדָר", "הַשֵּׁנִי.", "אֵין", "בֵּין", "אֲדָר", "הָרִאשׁוֹן", "לַאֲדָר", "שֵׁנִי", "אֶלָּא", "מִקְרָא", "מְגִילָּה", "וּמַתָּנוֹת", "לָאֶבְיוֹנִים:"]

inductive Task1114 where
  | reading | gifts | other
  deriving DecidableEq
open Task1114
def shifted1114 : Task1114 → Bool
  | reading | gifts => true
  | other => false
abbrev fulfilled1114 (intercalated first second : Bool) := if intercalated then second else first

theorem textualCase (i s : Bool) :
    ((words.drop 1).take 11 = ["קָרְאוּ", "אֶת", "הַמְּגִילָּה", "בַּאֲדָר", "הָרִאשׁוֹן", "וְנִתְעַבְּרָה", "הַשָּׁנָה", "קוֹרִין", "אוֹתָהּ", "בַּאֲדָר", "הַשֵּׁנִי."]) ∧
    (fulfilled1114 i true s = false ↔ i = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem consequence (t : Task1114) :
    ((words.drop 12).take 11 = ["אֵין", "בֵּין", "אֲדָר", "הָרִאשׁוֹן", "לַאֲדָר", "שֵׁנִי", "אֶלָּא", "מִקְרָא", "מְגִילָּה", "וּמַתָּנוֹת", "לָאֶבְיוֹנִים:"]) ∧
    (shifted1114 t = true ↔ t = reading ∨ t = gifts) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ReadingAgainAfterIntercalation
