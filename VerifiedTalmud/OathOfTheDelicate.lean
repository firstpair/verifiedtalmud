import VerifiedTalmud.Catalog
/-! 3:7:3. The first flag marks a delicate person who cannot eat the loaf and the second that eating it in the future is possible. An oath about the past binds only what would be in his power in the future. -/
namespace Talmud.OathOfTheDelicate
open Catalog

def words : List String := ["רִבִּי", "פִּינְחָס", "בָּעֵי.", "הָיָה", "אַסְתֶנֵיס.", "מֵאַחַר", "שֶׁאֵין", "בְּיָדוֹ", "לָבֹא", "אֵין", "בְּיָדוֹ", "לְשֶׁעָבַר."]

abbrev bindingPast (astenis futurePossible : Bool) := !astenis || futurePossible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pinchas» then decide ((words.drop 1).take 1 = ["פִּינְחָס"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-pinchas» = true ∧
     (words.drop 3).take 2 = ["הָיָה", "אַסְתֶנֵיס."]) ∧
    (bindingPast true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-pinchas» = true ∧
     (words.drop 5).take 7 = ["מֵאַחַר", "שֶׁאֵין", "בְּיָדוֹ", "לָבֹא", "אֵין", "בְּיָדוֹ", "לְשֶׁעָבַר."]) ∧
    (bindingPast a false = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.OathOfTheDelicate
