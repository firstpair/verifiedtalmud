import VerifiedTalmud.Catalog
/-! 10b:2–3. Removing the article from the word for the wall in Isaiah yields the question’s noun. He adds a preposition to walls and changes my heart to his heart. -/
namespace Talmud.HezekiahsWallAndTheHeart
open Catalog

def paragraph2 : List String := ["מיד", "(ישעיהו", "לח,", "ב)", "ויסב", "חזקיהו", "פניו", "אל", "הקיר", "ויתפלל", "אל", "ה'"]
def paragraph3 : List String := ["מאי", "קיר", "אמר", "רשב\"ל", "מקירות", "לבו", "שנא'", "(ירמיהו", "ד,", "יט)", "מעי", "מעי", "אוחילה", "קירות", "לבי", "וגו'"]

def words : List String := paragraph2 ++ paragraph3
abbrev wall114 (s : String) := s.toList.drop 1

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 1).take 1 = ["(ישעיהו"]) else
  if p = «hezekiah» then decide ((words.drop 5).take 1 = ["חזקיהו"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 1 = ["רשב\"ל"]) else
  if p = «jeremiah» then decide ((words.drop 19).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 4).take 5 = ["ויסב", "חזקיהו", "פניו", "אל", "הקיר"] ∧
     (words.drop 12).take 2 = ["מאי", "קיר"]) ∧
    (wall114 paragraph2[8]! = paragraph3[1]!.toList ∧ paragraph3[1]? = some "קיר") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «isaiah» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 16).take 2 = ["מקירות", "לבו"] ∧
     (words.drop 25).take 2 = ["קירות", "לבי"]) ∧
    (wall114 paragraph3[4]! = paragraph3[13]!.toList ∧ paragraph3[5]? = some "לבו" ∧ paragraph3[14]? = some "לבי") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HezekiahsWallAndTheHeart
