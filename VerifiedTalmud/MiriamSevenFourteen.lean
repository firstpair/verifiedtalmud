import VerifiedTalmud.Catalog
/-! 25a:3. Read the fourteen days as double the seven of the verse spoken to Moses. The derived term may not exceed its source. -/
namespace Talmud.MiriamSevenFourteen
open Catalog

def words : List String := ["גמ׳", "ור\"ט", "לית", "ליה", "דיו", "והא", "דיו", "דאורייתא", "הוא", "דתניא", "מדין", "ק\"ו", "כיצד", "(במדבר", "יב,", "יד)", "ויאמר", "ה'", "אל", "משה", "ואביה", "ירק", "ירק", "בפניה", "הלא", "תכלם", "שבעת", "ימים", "ק\"ו", "לשכינה", "ארבעה", "עשר", "יום", "אלא", "דיו", "לבא", "מן", "הדין", "להיות", "כנדון"]

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 19).take 1 = ["משה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 26).take 2 = ["שבעת", "ימים"] ∧
     (words.drop 30).take 3 = ["ארבעה", "עשר", "יום"]) ∧
    (a = 7 → b = 2*a → b = 14) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s d : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 34).take 6 = ["דיו", "לבא", "מן", "הדין", "להיות", "כנדון"]) ∧
    (s = 7 → d ≤ s → d < 14) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MiriamSevenFourteen
