import VerifiedTalmud.Catalog
/-! 49a:7. Count subjects at the beginning and end separately. Apply only the quoted objection to two closing subjects. Count the opening and closing separately, even if a subject recurs. -/
namespace Talmud.DualClosingObjection
open Catalog

def words : List String := ["רבה", "בר", "רב", "הונא", "איקלע", "לבי", "ריש", "גלותא", "פתח", "בחדא", "וסיים", "בתרתי", "אמר", "רב", "חסדא", "גבורתא", "למחתם", "בתרתי", "והתניא", "רבי", "אומר", "אין", "חותמין", "בשתים"]

abbrev objection (_opening closing : Nat) := closing = 2

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 0).take 1 = ["רבה"]) else
  if p = «rav-chisda» then decide ((words.drop 14).take 1 = ["חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 8).take 4 = ["פתח", "בחדא", "וסיים", "בתרתי"] ∧
     (words.drop 21).take 3 = ["אין", "חותמין", "בשתים"]) ∧
    (objection 1 2 ∧ ¬ objection 2 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 15).take 3 = ["גבורתא", "למחתם", "בתרתי"]) ∧
    (a+b = 3 → objection a b → a = 1) := by
  refine ⟨by decide, ?_⟩
  unfold objection
  omega

end Talmud.DualClosingObjection
