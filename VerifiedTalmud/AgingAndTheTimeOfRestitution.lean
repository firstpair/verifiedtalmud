import VerifiedTalmud.Catalog
/-! 9:2:1. Compare the anonymous valuation at theft with Meir’s exception for enslaved people. False for the second flag denotes the animal. Track availability of the alternative remedy only after aging. -/
namespace Talmud.AgingAndTheTimeOfRestitution
open Catalog

def words : List String := ["משנה:", "גָּזַל", "בְּהֵמָה", "וְהִזְקִינָה", "עֲבָדִים", "וְהִזְקִינוּ", "מְשַׁלֵּם", "כְּשָׁעַת", "הַגְּזֵילָה.", "רִבִּי", "מֵאִיר", "אוֹמֵר", "יֹאמַר", "לוֹ", "בָּעֲבָדִים", "הֲרֵי", "שֶׁלָּךְ", "לְפָנֶיךָ."]

abbrev returnAllowed (meir slave : Bool) := meir && slave

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 2 = ["רִבִּי", "מֵאִיר"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 8 = ["גָּזַל", "בְּהֵמָה", "וְהִזְקִינָה", "עֲבָדִים", "וְהִזְקִינוּ", "מְשַׁלֵּם", "כְּשָׁעַת", "הַגְּזֵילָה."] ∧
     (words.drop 9).take 9 = ["רִבִּי", "מֵאִיר", "אוֹמֵר", "יֹאמַר", "לוֹ", "בָּעֲבָדִים", "הֲרֵי", "שֶׁלָּךְ", "לְפָנֶיךָ."]) ∧
    (returnAllowed m s = true ↔ m = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 3 = ["מְשַׁלֵּם", "כְּשָׁעַת", "הַגְּזֵילָה."] ∧
     (words.drop 9).take 9 = ["רִבִּי", "מֵאִיר", "אוֹמֵר", "יֹאמַר", "לוֹ", "בָּעֲבָדִים", "הֲרֵי", "שֶׁלָּךְ", "לְפָנֶיךָ."]) ∧
    (returnAllowed true s ≠ returnAllowed false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AgingAndTheTimeOfRestitution
