import VerifiedTalmud.Catalog
/-! 6:3:3. Use the text’s distinction between a tree serving only as support and one producing fruit. Apply the explanation to the opening mishna. Growth means the vine has already extended into the space and has not been moved back. -/
namespace Talmud.ASeparateUseForTheFruitTree
open Catalog

def words : List String := ["מַה", "בֵּין", "אִילַן", "סְרָק", "מַה", "בֵּין", "אִילַן", "מַאֲכָל.", "אָדָם", "מְבַטֵּל", "אִילַן", "סְרָק", "עַל", "גַּבֵּי", "גַפְנוֹ", "וְאֵין", "אָדָם", "מְבַטֵּל", "אִילַן", "מַאֲכָל", "עַל", "גַּבֵּי", "גַפְנוֹ."]

abbrev subordinate1095 (fruit : Bool) := !fruit
abbrev sow1095 (fruit growth : Bool) := !(subordinate1095 fruit) && !growth

theorem textualCase (f : Bool) :
    ((words.drop 8).take 15 = ["אָדָם", "מְבַטֵּל", "אִילַן", "סְרָק", "עַל", "גַּבֵּי", "גַפְנוֹ", "וְאֵין", "אָדָם", "מְבַטֵּל", "אִילַן", "מַאֲכָל", "עַל", "גַּבֵּי", "גַפְנוֹ."]) ∧
    (subordinate1095 f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (g : Bool) :
    ((words.drop 0).take 8 = ["מַה", "בֵּין", "אִילַן", "סְרָק", "מַה", "בֵּין", "אִילַן", "מַאֲכָל."] ∧
     (words.drop 15).take 8 = ["וְאֵין", "אָדָם", "מְבַטֵּל", "אִילַן", "מַאֲכָל", "עַל", "גַּבֵּי", "גַפְנוֹ."]) ∧
    (sow1095 true g ≠ sow1095 false g ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ASeparateUseForTheFruitTree
