import VerifiedTalmud.Catalog
/-! 5:1:2. A bald spot in a vineyard is like a vineyard that dried up. Number of sides cleared: 1 for the interior, 4 for all sides. The bald spot is cleared in its interior, the dried vineyard on all its sides. -/
namespace Talmud.ABaldSpotInTheVineyard
open Catalog

def words : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹחָנָן", "הִיא", "קָרַחַת", "הַכֶּרֶם", "הִיא", "כֶּרֶם", "שֶׁחָרֵב.", "קָרַחַת", "הַכֶּרֶם", "מַקְרִיחִין", "אוֹתוֹ", "מֵאֶמְצָעִי.", "כֶּרֶם", "שֶׁחָרֵב", "מַקְרִיחִין", "אוֹתוֹ", "מִכָּל", "צְדָדָיו."]

abbrev clearFrom (baldSpot : Bool) : Nat := if baldSpot then 1 else 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 5 = ["הִיא", "קָרַחַת", "הַכֶּרֶם", "הִיא", "כֶּרֶם"]) ∧
    (clearFrom true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 5 = ["כֶּרֶם", "שֶׁחָרֵב", "מַקְרִיחִין", "אוֹתוֹ", "מִכָּל"]) ∧
    (clearFrom false = 4 ∧ clearFrom true < clearFrom false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ABaldSpotInTheVineyard
