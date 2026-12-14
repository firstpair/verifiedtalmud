import VerifiedTalmud.Catalog
/-! 10:1:6. The first flag selects Rabbi Yehuda’s view; the second records an onion of the Temple or of idol worship. The same flags. -/
namespace Talmud.EstimatedAsOnion
open Catalog

def words : List String := ["רַבָּנִין", "דְּקַיְסָרִין", "בְּעָיָין.", "וְהָדָא", "דְאָמַר", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "כָּל", "הָאִיסּוּרִין", "מְשַׁעֲרִין", "אוֹתָן", "כִּילּוּ", "בָּצָל", "כִּילוּ", "קֵפַלּוֹט", "דְּלֹא", "כְרִבִּי", "יוּדָה.", "מוֹדֵי", "רִבִּי", "יוּדָה", "בְּבָצָל", "שֶׁל", "הֶקְדֵּשׁ", "וּמוֹדֵה", "רִבִּי", "יוּדָה", "בְּבָצָל", "שֶׁל", "עֲבוֹדָה", "זָרָה."]

abbrev estimatedAsOnion (yehudaView holyOrIdolatrous : Bool) := !yehudaView || holyOrIdolatrous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 5).take 3 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 3 = ["מוֹדֵי", "רִבִּי", "יוּדָה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 7 = ["כָּל", "הָאִיסּוּרִין", "מְשַׁעֲרִין", "אוֹתָן", "כִּילּוּ", "בָּצָל", "כִּילוּ"]) ∧
    (estimatedAsOnion false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 6 = ["מוֹדֵי", "רִבִּי", "יוּדָה", "בְּבָצָל", "שֶׁל", "הֶקְדֵּשׁ"]) ∧
    (estimatedAsOnion true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.EstimatedAsOnion
