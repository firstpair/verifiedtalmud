import VerifiedTalmud.Catalog
/-! 6:1:6–7. The first flag marks a cooked dish, the second food that the sick eat with their bread. A rolled egg is both, so the vow covers it; food that is not a cooked dish is not covered. The flags are as above. The mishna permits the soft egg (and the ash-gourd); it is taken here not to be eaten as a relish with bread, so even as a cooked dish it is not covered. -/
namespace Talmud.EggsTheSickEatWithBread
open Catalog

def paragraph6 : List String := ["תַּנֵּי.", "אָסוּר", "בְּהִטְרִיּוֹת", "רַכּוֹת.", "שֶׁכֵּן", "דֶּרֶךְ", "הָרוֹפֶא", "לוֹכַל", "פִּתּוֹ", "בָהֶן.", "אָמַר", "רַב", "חִסְדָּא.", "אָסוּר", "בְּבֵיצָה", "מְגוּלְגֶּלֶת.", "שֶׁכֵּן", "דֶּרֶךְ", "הַחוֹלֶה", "לוֹכַל", "פִּתּוֹ", "בָהּ."]
def paragraph7 : List String := ["וּמוּתָּר", "בְּבֵיצָה", "טְרוֹמֵיטָא.", "רוֹפֵיטוֹן.", "וּבְדַלַּעַת", "הָרְמוּצָה.", "אָמַר", "רִבִּי", "חֲנִינָה", "כְּמִין", "דְּלַעַת", "מָרָה", "וְהֵן", "מְמַתְּקִין", "אוֹתָהּ", "בְּרִימְצָא."]

def words : List String := paragraph6 ++ paragraph7
abbrev forbiddenAsCooked (cookedDish breadRelish : Bool) := cookedDish && breadRelish

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 10).take 3 = ["אָמַר", "רַב", "חִסְדָּא."]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 13).take 3 = ["אָסוּר", "בְּבֵיצָה", "מְגוּלְגֶּלֶת."]) ∧
    (forbiddenAsCooked true true = true ∧ forbiddenAsCooked false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 22).take 3 = ["וּמוּתָּר", "בְּבֵיצָה", "טְרוֹמֵיטָא."]) ∧
    (forbiddenAsCooked c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.EggsTheSickEatWithBread
