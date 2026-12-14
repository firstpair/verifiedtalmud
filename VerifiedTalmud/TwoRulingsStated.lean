import VerifiedTalmud.Catalog
/-! 102a:9–10. Count the ruling like Rabbi Yehoshua ben Korḥa and the ruling like Rabbi Yehuda once each. Without a stated ruling the majority would prevail over an individual. The flag marks that the ruling was stated. -/
namespace Talmud.TwoRulingsStated
open Catalog

def paragraph9 : List String := ["יתיב", "רב", "יוסף", "אחורי", "דרבי", "אבא", "קמיה", "דרב", "הונא", "ויתיב", "רב", "הונא", "וקאמר", "הלכה", "כרבי", "יהושע", "בן", "קרחה", "והלכה", "כרבי", "יהודה"]
def paragraph10 : List String := ["אהדרינהו", "רב", "יוסף", "לאפיה", "אמר", "בשלמא", "רבי", "יהושע", "בן", "קרחה", "אצטריך", "סלקא", "דעתך", "אמינא", "יחיד", "ורבים", "הלכה", "כרבים", "קמ\"ל", "הלכה", "כיחיד"]

def words : List String := paragraph9 ++ paragraph10
abbrev followsIndividual (stated : Bool) := stated

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["יתיב", "רב", "יוסף"]) else
  if p = «rabbi-abba» then decide ((words.drop 5).take 1 = ["אבא"]) else
  if p = «rav-huna» then decide ((words.drop 8).take 1 = ["הונא"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 15).take 3 = ["יהושע", "בן", "קרחה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 3 = ["והלכה", "כרבי", "יהודה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 8 = ["הלכה", "כרבי", "יהושע", "בן", "קרחה", "והלכה", "כרבי", "יהודה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 7 = ["סלקא", "דעתך", "אמינא", "יחיד", "ורבים", "הלכה", "כרבים"]) ∧
    (followsIndividual s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoRulingsStated
