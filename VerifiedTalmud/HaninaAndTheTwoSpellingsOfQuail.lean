import VerifiedTalmud.Catalog
/-! 75b:6. Each form has four consonants. Only the initial consonant differs, leaving the three-letter ending identical. Remove the preposition in each explanatory word. The first remaining letter of the expression for tranquility matches the written form, and the second comparison echoes the read form. -/
namespace Talmud.HaninaAndTheTwoSpellingsOfQuail
open Catalog

def words : List String := ["כתיב", "שליו", "וקרינן", "סליו", "אמר", "רבי", "חנינא", "צדיקים", "אוכלין", "אותו", "בשלוה", "רשעים", "אוכלין", "אותו", "ודומה", "להן", "כסילוין"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def written := letters (((words.drop 1).take 1).headD "")
def readForm := letters (((words.drop 3).take 1).headD "")

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 6).take 1 = ["חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 4 = ["כתיב", "שליו", "וקרינן", "סליו"]) ∧
    (written.length = 4 ∧ written.tail = readForm.tail ∧ written.head? ≠ readForm.head?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 7).take 4 = ["צדיקים", "אוכלין", "אותו", "בשלוה"] ∧
     (words.drop 14).take 3 = ["ודומה", "להן", "כסילוין"]) ∧
    ((letters (((words.drop 10).take 1).headD "")).tail.head? = written.head? ∧ (letters (((words.drop 16).take 1).headD "")).tail.head? = readForm.head?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaninaAndTheTwoSpellingsOfQuail
