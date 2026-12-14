import VerifiedTalmud.Catalog
/-! 21b:17. Count one loaf and one pot. Neither item may exceed one. -/
namespace Talmud.OneLoafOnePot
open Catalog

def words : List String := ["ורב", "הונא", "לטעמיה", "דאמר", "רב", "הונא", "מי", "שלא", "הניח", "עירובי", "תבשילין", "אופין", "לו", "פת", "אחת", "ומבשלין", "לו", "קדרה", "אחת"]

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 1 = ["הונא"]) else
  false

theorem textualCase (b p : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 11).take 8 = ["אופין", "לו", "פת", "אחת", "ומבשלין", "לו", "קדרה", "אחת"]) ∧
    (b = 1 → p = 1 → b + p = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b p : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 6).take 5 = ["מי", "שלא", "הניח", "עירובי", "תבשילין"]) ∧
    (b ≤ 1 → p ≤ 1 → b + p ≤ 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OneLoafOnePot
