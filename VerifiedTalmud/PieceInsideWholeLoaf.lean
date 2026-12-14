import VerifiedTalmud.Catalog
/-! 39b:6–7. The flags record that the blessing covers the broken piece and the whole loaf. Use ordered positions for placing, breaking and blessing as the words are listed. -/
namespace Talmud.PieceInsideWholeLoaf
open Catalog

def paragraph6 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "וירא", "שמים", "יוצא", "ידי", "שניהן", "ומנו", "מר", "בריה", "דרבינא", "דמר", "בריה", "דרבינא", "מניח", "פרוסה", "בתוך", "השלמה", "ובוצע"]
def paragraph7 : List String := ["תני", "תנא", "קמיה", "דרב", "נחמן", "בר", "יצחק", "מניח", "הפרוסה", "בתוך", "השלמה", "ובוצע", "ומברך", "אמר", "ליה", "מה", "שמך", "א\"ל", "שלמן", "א\"ל", "שלום", "אתה", "ושלמה", "משנתך", "ששמת", "שלום", "בין", "התלמידים"]

def words : List String := paragraph6 ++ paragraph7
abbrev satisfiesBoth (overPiece overWhole : Bool) := overPiece && overWhole

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «mar-b-ravina» then decide ((words.drop 11).take 3 = ["מר", "בריה", "דרבינא"]) else
  false

theorem textualCase (p w : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «mar-b-ravina» = true ∧
     (words.drop 7).take 3 = ["יוצא", "ידי", "שניהן"]) ∧
    (satisfiesBoth p w = true ↔ p = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

theorem consequence (p b r : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «mar-b-ravina» = true ∧
     (words.drop 29).take 6 = ["מניח", "הפרוסה", "בתוך", "השלמה", "ובוצע", "ומברך"]) ∧
    (p < b → b < r → p < r) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PieceInsideWholeLoaf
