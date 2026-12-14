import VerifiedTalmud.Catalog
/-! 94a:12. Rav Ḥiyya, identified with Rav Ḥiyya bar Ashi as in the English, would put water on Rav’s shoes; Rav did not treat this as laundering. The shoes were of hard leather, and the ruling follows the Rabbis; wetting soft leather would be laundering. -/
namespace Talmud.WaterOnRavsHardShoes
open Catalog

def words : List String := ["והאמר", "רב", "חייא", "זימנין", "סגיאין", "הוה", "קאימנא", "קמיה", "דרב", "ושכשיכי", "ליה", "מסאניה", "במיא", "בקשין", "וכרבנן"]

abbrev isLaundering (softLeather : Bool) : Bool := softLeather

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 1).take 2 = ["רב", "חייא"]) else
  if p = «rav» then decide ((words.drop 8).take 1 = ["דרב"]) else
  false

theorem textualCase  :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 4 = ["ושכשיכי", "ליה", "מסאניה", "במיא"]) ∧
    (isLaundering false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 2 = ["בקשין", "וכרבנן"]) ∧
    (isLaundering true = true ∧ isLaundering false ≠ isLaundering true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaterOnRavsHardShoes
