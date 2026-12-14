import VerifiedTalmud.Catalog
/-! 78a:20–22. A true flag marks a ladder in that position and false marks straw. Rabba answers Rav Yosef that the foot cannot climb. The answers depend only on whether the middle is a ladder. Bare Rabba answering Rav Yosef is taken as Rabba bar Naḥmani. -/
namespace Talmud.LaddersAndStrawBetween
open Catalog

def paragraph20 : List String := ["בעא", "מיניה", "רב", "יוסף", "מרבה", "סולם", "מכאן", "וסולם", "מכאן", "וקשין", "באמצע", "מהו"]
def paragraph21 : List String := ["אמר", "ליה", "אין", "כף", "הרגל", "עולה", "בהן"]
def paragraph22 : List String := ["קשין", "מכאן", "וקשין", "מכאן", "וסולם", "באמצע", "מהו", "אמר", "ליה", "הרי", "כף", "הרגל", "עולה", "בהן"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev climbable (left middle right : Bool) := middle

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["רב", "יוסף"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 4).take 1 = ["מרבה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 5).take 7 = ["סולם", "מכאן", "וסולם", "מכאן", "וקשין", "באמצע", "מהו"] ∧
     (words.drop 14).take 5 = ["אין", "כף", "הרגל", "עולה", "בהן"]) ∧
    (climbable true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a m b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 23).take 10 = ["וסולם", "באמצע", "מהו", "אמר", "ליה", "הרי", "כף", "הרגל", "עולה", "בהן"]) ∧
    (climbable a m b = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> cases b <;> decide

end Talmud.LaddersAndStrawBetween
