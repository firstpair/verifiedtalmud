import VerifiedTalmud.Catalog
/-! 39a:12–13. A true flag means the flavor improves the food. The sharpness of asafoetida is said to turn the residue on the knife into an improvement. The flags mark a ḥaver and the servant of a ḥaver. The case concerns Rabbi Levi’s servant after his master’s death. -/
namespace Talmud.AsafoetidaSliceAndServant
open Catalog

def paragraph12 : List String := ["והקורט", "של", "חילתית:", "מ\"ט", "משום", "דמפסקי", "ליה", "בסכינא", "אע\"ג", "דאמר", "מר", "נותן", "טעם", "לפגם", "מותר", "אגב", "חורפיה", "דחילתיתא", "מחליא", "ליה", "שמנוניתא", "והוה", "ליה", "כנותן", "טעם", "לשבח", "ואסור"]
def paragraph13 : List String := ["עבדיה", "דר'", "לוי", "הוה", "קא", "מזבין", "חילתיתא", "כי", "נח", "נפשיה", "דר'", "לוי", "אתו", "לקמיה", "דרבי", "יוחנן", "אמרו", "ליה", "מהו", "למיזבן", "מיניה", "אמר", "להו", "עבדו", "של", "חבר", "הרי", "הוא", "כחבר"]

def words : List String := paragraph12 ++ paragraph13
abbrev forbidden (improves : Bool) := improves
abbrev trusted (haver servantOfHaver : Bool) := haver || servantOfHaver

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 29).take 1 = ["לוי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 42).take 1 = ["יוחנן"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 4 = ["נותן", "טעם", "לפגם", "מותר"] ∧
     (words.drop 23).take 4 = ["כנותן", "טעם", "לשבח", "ואסור"]) ∧
    (forbidden i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 50).take 6 = ["עבדו", "של", "חבר", "הרי", "הוא", "כחבר"]) ∧
    (trusted false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AsafoetidaSliceAndServant
