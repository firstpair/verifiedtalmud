import VerifiedTalmud.Catalog
/-! 7:2:2. Use Rabbi Ila’s short name La. Hold the worker’s other qualifications fixed. Treat peeling figs and sucking grapes as the two selective practices identified here. -/
namespace Talmud.FruitAndSelectiveEatingInTheVineyard
open Catalog

def words : List String := ["הלכה:", "אֵילּוּ", "אוֹכְלִין", "מִן", "הַתּוֹרָה", "כול׳.", "אָמַר", "רִבִּי", "לָא.", "כִּי", "תָבוֹא", "בְּכֶרֶם", "רֵעֶיךָ.", "וְכִי", "עָלַת", "עַל", "דַּעַת", "שֶׁיֹּאכַל", "עֵצִים", "וָאֲבָנִים.", "מַה", "תַלְמוּד", "לוֹמַר", "עֲנָבִים.", "שֶׁלֹּא", "יִקְלַף", "בַּתְּאֵינִים", "וִימַצְמֵץ", "בָּעֲנָבִים."]

abbrev passesFruitTest (fruit selective : Bool) := fruit && !selective

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 7).take 2 = ["רִבִּי", "לָא."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 6).take 7 = ["אָמַר", "רִבִּי", "לָא.", "כִּי", "תָבוֹא", "בְּכֶרֶם", "רֵעֶיךָ."] ∧
     (words.drop 13).take 7 = ["וְכִי", "עָלַת", "עַל", "דַּעַת", "שֶׁיֹּאכַל", "עֵצִים", "וָאֲבָנִים."]) ∧
    (passesFruitTest false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f s : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 20).take 9 = ["מַה", "תַלְמוּד", "לוֹמַר", "עֲנָבִים.", "שֶׁלֹּא", "יִקְלַף", "בַּתְּאֵינִים", "וִימַצְמֵץ", "בָּעֲנָבִים."]) ∧
    (passesFruitTest f s ≠ f ↔ f = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.FruitAndSelectiveEatingInTheVineyard
