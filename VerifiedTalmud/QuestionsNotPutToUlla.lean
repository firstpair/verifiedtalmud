import VerifiedTalmud.Catalog
/-! 37b:9–10. The flag records that he foresees Ulla’s answer, that this is simply a pot-made product. Count one question from each. -/
namespace Talmud.QuestionsNotPutToUlla
open Catalog

def paragraph9 : List String := ["יתיב", "רבה", "ורב", "יוסף", "אחוריה", "דרבי", "זירא", "ויתיב", "ר'", "זירא", "קמיה", "דעולא", "אמר", "ליה", "רבה", "לר'", "זירא", "בעי", "מיניה", "מעולא", "הדביק", "מבפנים", "והרתיח", "מבחוץ", "מהו", "אמר", "ליה", "מאי", "אימא", "ליה", "דאי", "אמינא", "ליה", "אמר", "לי", "הי", "ניהו", "מעשה", "אילפס"]
def paragraph10 : List String := ["א\"ל", "רב", "יוסף", "לרבי", "זירא", "בעו", "מיניה", "מעולא", "הדביק", "מבפנים", "ואבוקה", "כנגדו", "מהו", "אמר", "ליה", "מאי", "אימא", "ליה", "דאי", "אמינא", "ליה", "אמר", "לי", "רוב", "עניים", "עושין", "כן"]

def words : List String := paragraph9 ++ paragraph10
abbrev worthAsking (answerForeseen : Bool) := !answerForeseen

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 4 = ["יתיב", "רבה", "ורב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 40).take 4 = ["רב", "יוסף", "לרבי", "זירא"]) else
  if p = «rav-zera» then decide ((words.drop 9).take 3 = ["זירא", "קמיה", "דעולא"]) else
  if p = «ulla» then decide ((words.drop 10).take 2 = ["קמיה", "דעולא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 20).take 5 = ["הדביק", "מבפנים", "והרתיח", "מבחוץ", "מהו"]) ∧
    (worthAsking f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 47).take 5 = ["הדביק", "מבפנים", "ואבוקה", "כנגדו", "מהו"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.QuestionsNotPutToUlla
