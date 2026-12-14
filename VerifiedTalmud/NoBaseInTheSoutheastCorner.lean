import VerifiedTalmud.Catalog
/-! 54a:4–5. Rav: the base was not built there; Levi: it was built, but blood was not placed on it. The flag marks Rav’s view; the result says whether a base stood there. The base ran along all the north and west sides and took one cubit on the south and one on the east, together two cubits. -/
namespace Talmud.NoBaseInTheSoutheastCorner
open Catalog

def paragraph4 : List String := ["מאי", "לא", "הוה", "לה", "יסוד", "רב", "אמר", "בבנין", "לוי", "אמר", "בדמים", "רב", "מתרגם", "באחסנתיה", "יתבני", "מדבחא", "לוי", "מתרגם", "באחסנתיה", "יתבני", "מקדשא", "מקום", "מקודש", "לדמים"]
def paragraph5 : List String := ["תא", "שמע", "היסוד", "היה", "מהלך", "על", "פני", "כל", "הצפון", "ועל", "פני", "כל", "המערב", "אוכל", "בדרום", "אמה", "אחת", "ובמזרח", "אמה", "אחת", "מאי", "אוכל", "נמי", "בדמים"]

def words : List String := paragraph4 ++ paragraph5
abbrev baseSouth : Nat := 1
abbrev baseEast : Nat := 1
abbrev builtThere (rav : Bool) := !rav

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 3 = ["רב", "אמר", "בבנין"]) else
  if p = «levi» then decide ((words.drop 8).take 3 = ["לוי", "אמר", "בדמים"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi» = true ∧
     (words.drop 5).take 6 = ["רב", "אמר", "בבנין", "לוי", "אמר", "בדמים"]) ∧
    (builtThere r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «levi» = true ∧
     (words.drop 37).take 7 = ["אוכל", "בדרום", "אמה", "אחת", "ובמזרח", "אמה", "אחת"]) ∧
    (baseSouth + baseEast = 2 ∧ baseSouth = baseEast) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoBaseInTheSoutheastCorner
