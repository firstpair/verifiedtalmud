import VerifiedTalmud.Catalog
/-! 5:6:2. A true flag marks ritually pure food; false marks suspicion of libation wine. Rabbi Ḥama, who reports the ruling, is not linked because several sages bear the name. The paragraph says Rabbi Meir and the Rabbis alike are strict about purities and lenient about libation wine. -/
namespace Talmud.PartitionedCourtyardTwoStandards
open Catalog

def words : List String := ["הלכה:", "הַמַּנִּיחַ", "אֶת", "הַנָּכְרִי", "בַחֲנוּתוֹ", "כול׳.", "וּכְרִבִּי", "מֵאִיר.", "דְּרִבִּי", "מֵאִיר", "אָמַר.", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "הַבַּיִת", "טָמֵא.", "רִבִּי", "חָמָא", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה.", "בְּחָצֵר", "הַחֲלוּקָה", "בִּמְסִיפָּס", "בְּטְהֳרוֹת", "טָמֵא.", "בְּיֵין", "נֶסֶךְ", "טָהוֹר.", "וְהָא", "רִבִּי", "מֵאִיר", "מַחְמִיר", "בָּטָהֳרוּת", "וּמֵיקִל", "בְּיֵין", "נֶסֶךְ.", "אוּף", "רַבָּנִן", "מַחְמִירִין", "בָּטָהֳרוּת", "וּמֵקִילִין", "בְּיֵין", "נֶסֶךְ."]

abbrev affected (purities : Bool) : Bool := purities

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 1 = ["מֵאִיר"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 21).take 3 = ["יוֹסֵי", "בַּר", "חֲנִינָה."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 27).take 2 = ["בְּטְהֳרוֹת", "טָמֵא."] ∧
     (words.drop 29).take 3 = ["בְּיֵין", "נֶסֶךְ", "טָהוֹר."]) ∧
    (affected p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 42).take 5 = ["מַחְמִירִין", "בָּטָהֳרוּת", "וּמֵקִילִין", "בְּיֵין", "נֶסֶךְ."]) ∧
    (affected a = affected b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PartitionedCourtyardTwoStandards
