import VerifiedTalmud.Catalog
/-! 3:1:11. Hold the intention to cut fixed. The two hypothetical classifications are provisional confinement and definitive determination. Each candidate verdict fails in one of the two proposed branches. This preserves the question as posed. -/
namespace Talmud.ClothIntendedForCutting
open Catalog

def words : List String := ["בֶּגֶד", "גְּדוֹל", "שֶׁצְּבָעוֹ", "עַל", "מְנָת", "לְחוֹתְכוֹ", "מַה", "אַתְּ", "עֲבַד", "לָהּ", "כְּמוּסְגָּר", "אוֹ", "כְּמוּחְלָט.", "אִין", "תַּעֲבְדִּינֵיהּ", "כְּמוּסְגָּר", "מוּתָּר.", "אִין", "תַּעֲבְדִּינֵיהּ", "כְּמוּחְלָט", "אָסוּר."]

abbrev ruling71 (definitive : Bool) := !definitive

theorem textualCase (d : Bool) :
    ((words.drop 0).take 6 = ["בֶּגֶד", "גְּדוֹל", "שֶׁצְּבָעוֹ", "עַל", "מְנָת", "לְחוֹתְכוֹ"] ∧
     (words.drop 13).take 8 = ["אִין", "תַּעֲבְדִּינֵיהּ", "כְּמוּסְגָּר", "מוּתָּר.", "אִין", "תַּעֲבְדִּינֵיהּ", "כְּמוּחְלָט", "אָסוּר."]) ∧
    (ruling71 d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (v : Bool) :
    ((words.drop 6).take 7 = ["מַה", "אַתְּ", "עֲבַד", "לָהּ", "כְּמוּסְגָּר", "אוֹ", "כְּמוּחְלָט."]) ∧
    (¬ (ruling71 true = v ∧ ruling71 false = v)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ClothIntendedForCutting
