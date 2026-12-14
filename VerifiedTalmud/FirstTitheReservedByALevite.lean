import VerifiedTalmud.Catalog
/-! 63a:4–7. The first flag marks that the seller reserved the right in the sale, the second that the buyer sold the field and the chain was broken. Once sold, even if bought back, the reservation ends. One who sells a house on condition that the upper storey is his keeps the upper storey: a reservation in the sale holds. -/
namespace Talmud.FirstTitheReservedByALevite
open Catalog

def paragraph4 : List String := ["תנו", "רבנן", "בן", "לוי", "שמכר", "שדה", "לישראל", "ואמר", "לו", "על", "מנת", "שמעשר", "ראשון", "שלי", "מעשר", "ראשון", "שלו", "ואם", "אמר", "לי", "ולבניי", "מת", "יתן", "לבניו"]
def paragraph5 : List String := ["ואם", "אמר", "לו", "כל", "זמן", "שהשדה", "זו", "בידך", "מכרה", "וחזר", "ולקחה", "אין", "לו", "עליו", "כלום"]
def paragraph6 : List String := ["אמאי", "אין", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם", "כיון", "דאמר", "ליה", "על", "מנת", "שמעשר", "ראשון", "שלי", "שיורי", "שייריה", "למקום", "מעשר"]
def paragraph7 : List String := ["אמר", "ריש", "לקיש", "זאת", "אומרת", "המוכר", "בית", "לחבירו", "ואמר", "לו", "על", "מנת", "שדיוטא", "העליונה", "שלי", "דיוטא", "העליונה", "שלו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev retains (reservedInSale chainBroken : Bool) : Bool := reservedInSale && !chainBroken

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 59).take 3 = ["אמר", "ריש", "לקיש"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 27).take 12 = ["כל", "זמן", "שהשדה", "זו", "בידך", "מכרה", "וחזר", "ולקחה", "אין", "לו", "עליו", "כלום"]) ∧
    (retains r true = false ∧ retains true false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 62).take 12 = ["זאת", "אומרת", "המוכר", "בית", "לחבירו", "ואמר", "לו", "על", "מנת", "שדיוטא", "העליונה", "שלי"]) ∧
    (retains true b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FirstTitheReservedByALevite
