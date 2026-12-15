import VerifiedTalmud.Catalog
/-! 62a:4–5. The four example owners are Reuven, Shimon, Levi and Yehuda. Test the two paired descriptions that Rav contrasts with the wording indicating a triangle. Compare east and west under Reuven with a case where only the east belongs to him. Erase duplicates to simulate a deed listing names alone. -/
namespace Talmud.OppositeOwnersAndTheTriangularExtension
open Catalog

def paragraph4 : List String := ["ומודה", "רב", "היכא", "דאיכא", "מצר", "ראובן", "ושמעון", "מחד", "גיסא", "ומצר", "לוי", "ויהודה", "מחד", "גיסא", "מדהוה", "ליה", "למכתב", "ליה", "דראובן", "כנגד", "לוי", "ודשמעון", "כנגד", "יהודה", "ולא", "כתב", "ליה", "שמע", "מינה", "כנגד", "ראש", "תור", "הוא", "דאמר", "ליה"]
def paragraph5 : List String := ["מצר", "ראובן", "מזרח", "ומערב", "ומצר", "שמעון", "צפון", "ודרום", "צריך", "למכתב", "ליה", "מצר", "ראובן", "רוחין", "תרין", "ומצר", "שמעון", "רוחין", "תרין"]

def words : List String := paragraph4 ++ paragraph5
abbrev pairedHalf (first second levi judah : Bool) := (first && !second && levi && !judah) || (!first && second && !levi && judah)
abbrev owners (east west north south : Bool) := [east,west,north,south]
abbrev named (sides : List Bool) := sides.eraseDups

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 2 = ["ומודה", "רב"] ∧
     (words.drop 18).take 9 = ["דראובן", "כנגד", "לוי", "ודשמעון", "כנגד", "יהודה", "ולא", "כתב", "ליה"] ∧
     (words.drop 29).take 6 = ["כנגד", "ראש", "תור", "הוא", "דאמר", "ליה"]) ∧
    (pairedHalf true false true false = true ∧ pairedHalf false true false true = true ∧ pairedHalf true true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 35).take 8 = ["מצר", "ראובן", "מזרח", "ומערב", "ומצר", "שמעון", "צפון", "ודרום"] ∧
     (words.drop 46).take 8 = ["מצר", "ראובן", "רוחין", "תרין", "ומצר", "שמעון", "רוחין", "תרין"]) ∧
    (named (owners true true false false) = named (owners true false false false) ∧ owners true true false false ≠ owners true false false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OppositeOwnersAndTheTriangularExtension
