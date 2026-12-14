import VerifiedTalmud.Catalog
/-! 64b:4–5. The first flag marks two adjacent generalizations, the second that a detail is placed between them, as they say in the West. Plain Ravina is taken as ravina-(i). The flags mark movable property and intrinsic monetary value; land, which is not movable, and documents, which have no intrinsic value, are excluded. -/
namespace Talmud.DetailBetweenTwoGeneralizations
open Catalog

def paragraph4 : List String := ["אמרי", "והא", "שני", "כללות", "דסמיכי", "אהדדי", "נינהו", "אמר", "רבינא", "כדאמרי", "במערבא", "כל", "מקום", "שאתה", "מוצא", "שני", "כללות", "הסמוכים", "זה", "לזה", "הטל", "פרט", "ביניהם", "ודונם", "בכלל", "ופרט"]
def paragraph5 : List String := ["שדי", "שור", "בין", "המצא", "לתמצא", "לאתויי", "מאי", "אי", "לאתויי", "ב\"ח", "מחיים", "נפקא", "אלא", "לאתויי", "דבר", "שאין", "בעלי", "חיים", "ודרוש", "הכי", "מה", "הפרט", "מפורש", "דבר", "המטלטל", "וגופו", "ממון", "אף", "כל", "דבר", "המטלטל", "וגופו", "ממון"]

def words : List String := paragraph4 ++ paragraph5
abbrev readAsKlalPratKlal (adjacentGeneralizations detailPlacedBetween : Bool) := !adjacentGeneralizations || detailPlacedBetween
abbrev includedLikeDetail (movable intrinsicValue : Bool) := movable && intrinsicValue

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 7).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 11).take 12 = ["כל", "מקום", "שאתה", "מוצא", "שני", "כללות", "הסמוכים", "זה", "לזה", "הטל", "פרט", "ביניהם"]) ∧
    (readAsKlalPratKlal true true = true ∧ readAsKlalPratKlal true false = false ∧ readAsKlalPratKlal false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (v m : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 46).take 7 = ["מה", "הפרט", "מפורש", "דבר", "המטלטל", "וגופו", "ממון"]) ∧
    (includedLikeDetail true true = true ∧ includedLikeDetail false v = false ∧ includedLikeDetail m false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases m <;> decide

end Talmud.DetailBetweenTwoGeneralizations
