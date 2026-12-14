import VerifiedTalmud.Catalog
/-! 101a:3. It counts only where the meal is eaten; the flags mark reciting it at the meal’s place and eating there. Moving from house to house is a change of place, but moving within one house is not; this is their initial understanding (סבור מינה), which the Gemara revisits outside this paragraph. -/
namespace Talmud.KiddushOnlyWhereOneEats
open Catalog

def words : List String := ["ואזדא", "שמואל", "לטעמיה", "דאמר", "שמואל", "אין", "קידוש", "אלא", "במקום", "סעודה", "סבור", "מינה", "הני", "מילי", "מבית", "לבית", "אבל", "ממקום", "למקום", "בחד", "ביתא", "לא"]

abbrev fulfilled (atMealPlace ate : Bool) : Bool := atMealPlace && ate
abbrev changesPlace (otherHouse otherRoom : Bool) : Bool := otherHouse

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 2 = ["שמואל", "לטעמיה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 5 = ["אין", "קידוש", "אלא", "במקום", "סעודה"]) ∧
    (fulfilled false a = false ∧ fulfilled true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 6 = ["אבל", "ממקום", "למקום", "בחד", "ביתא", "לא"]) ∧
    (changesPlace false r = false ∧ changesPlace true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.KiddushOnlyWhereOneEats
