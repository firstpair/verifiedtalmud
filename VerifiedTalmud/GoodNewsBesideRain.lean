import VerifiedTalmud.Catalog
/-! 9:2:19. The flags record the two halves of the proverb, cold water and good news. The explanation rests on the pairing in the verse. The model is symmetric in its two parts. -/
namespace Talmud.GoodNewsBesideRain
open Catalog

def words : List String := ["וְכִי", "מַה", "רָאוּ", "לִסְמוֹךְ", "בְּשׂוֹרוֹת", "טוֹבוֹת", "לִגְשָׁמִים.", "רִבִּי", "בֶּרֶכְיָה", "בְּשֵׁם", "רִבִּי", "לֵוִי", "עַל", "שֵׁם", "מַיִם", "קָרִים", "עַל", "נֶפֶשׁ", "עֲיֵיפָה", "שְׁמוּעָה", "טוֹבָה", "מֵאֶרֶץ", "מֶרְחָק."]

abbrev joined (water news : Bool) := water && news

def inPassage (p : Person) : Bool :=
  if p = «rabbi-berekhyah» then decide ((words.drop 8).take 1 = ["בֶּרֶכְיָה"]) else
  if p = «rabbi-levi» then decide ((words.drop 11).take 1 = ["לֵוִי"]) else
  false

theorem textualCase (w n : Bool) :
    (inPassage «rabbi-berekhyah» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 14).take 5 = ["מַיִם", "קָרִים", "עַל", "נֶפֶשׁ", "עֲיֵיפָה"]) ∧
    (joined w n = true ↔ w = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases n <;> decide

theorem consequence (w n : Bool) :
    (inPassage «rabbi-berekhyah» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 0).take 7 = ["וְכִי", "מַה", "רָאוּ", "לִסְמוֹךְ", "בְּשׂוֹרוֹת", "טוֹבוֹת", "לִגְשָׁמִים."]) ∧
    (joined w n = joined n w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases n <;> decide

end Talmud.GoodNewsBesideRain
