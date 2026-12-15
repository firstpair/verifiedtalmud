import VerifiedTalmud.Catalog
/-! 81b:2–5. The number counts trees bought. Rabba says Rabbi Meir is unsure whether one tree carries its ground, and the Rabbis are unsure of two. Out of doubt one brings first fruits but does not recite. Tithes: 0 great teruma, 1 first tithe, 2 second tithe, 3 poor man’s tithe. The great teruma, the second tithe and the poor man’s tithe can all go to a priest (a poor priest for the last). Only the Levite’s first tithe is in question. -/
namespace Talmud.FirstFruitsBroughtInDoubt
open Catalog

def paragraph2 : List String := ["אמר", "רבה", "מאי", "קושיא", "דלמא", "ר\"מ", "באילן", "אחד", "ספוקי", "מספקא", "ליה", "ורבנן", "בשני", "אילנות", "ספוקי", "מספקא", "להו"]
def paragraph3 : List String := ["ומי", "מספקא", "ליה", "והא", "קתני", "לפי", "שלא", "קנה", "קרקע", "דברי", "ר\"מ", "אימא", "שמא", "לא", "קנה", "קרקע"]
def paragraph4 : List String := ["וליחוש", "דדלמא", "לאו", "ביכורים", "נינהו", "וקא", "מעייל", "חולין", "לעזרה", "דמקדיש", "להו", "והא", "בעי", "מיכלינהו", "דפריק", "להו", "ודלמא", "לאו", "בכורים", "נינהו", "וקא", "מפקע", "להו", "מתרומה", "ומעשר", "דמפריש", "להו"]
def paragraph5 : List String := ["בשלמא", "תרומה", "גדולה", "יהיב", "לה", "לכהן", "מעשר", "שני", "נמי", "יהיב", "ליה", "לכהן", "מעשר", "עני", "נמי", "יהיב", "ליה", "לכהן", "עני", "אלא", "מעשר", "ראשון", "דלוי", "הוא", "למאן", "יהיב", "ליה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev bringRecite (doubt : Bool) : Bool × Bool := (true, !doubt)
abbrev doubtful (p : Person) (trees : Nat) : Bool := if p = «rabbi-meir» then trees == 1 else trees == 2
abbrev toPriestOk (tithe : Nat) : Bool := tithe != 1

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rabbi-meir» then decide ((words.drop 5).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 11 = ["אמר", "רבה", "מאי", "קושיא", "דלמא", "ר\"מ", "באילן", "אחד", "ספוקי", "מספקא", "ליה"]) ∧
    (bringRecite (doubtful «rabbi-meir» 1) = (true, false) ∧ doubtful «rabbi-meir» 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 72).take 7 = ["מעשר", "עני", "נמי", "יהיב", "ליה", "לכהן", "עני"]) ∧
    (toPriestOk 0 = true ∧ toPriestOk 2 = true ∧ toPriestOk 3 = true ∧ toPriestOk 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstFruitsBroughtInDoubt
