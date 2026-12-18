import VerifiedTalmud.Catalog
/-! 65b:1. He gives shoes more often than clothing. In the mountains three pairs a year are needed. -/
namespace Talmud.ThreePairsOfShoes
open Catalog

def words : List String := ["האי", "תנא", "שליח", "ערטלאי", "ורמי", "מסאני", "אמר", "ליה", "תנא", "במקום", "הרים", "קאי", "דלא", "סגיא", "בלא", "תלתא", "זוגי", "מסאני", "ואגב", "אורחיה", "קא", "משמע", "לן", "דניתבינהו", "ניהלה", "במועד", "כי", "היכי", "דניהוי", "לה", "שמחה", "בגוייהו:"]

abbrev shoes2468 : Nat := 3
abbrev clothes2468 : Nat := 1

theorem textualCase  :
    ((words.drop 0).take 6 = ["האי", "תנא", "שליח", "ערטלאי", "ורמי", "מסאני"]) ∧
    (shoes2468 > clothes2468) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["דלא", "סגיא", "בלא", "תלתא", "זוגי", "מסאני"]) ∧
    (shoes2468 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreePairsOfShoes
