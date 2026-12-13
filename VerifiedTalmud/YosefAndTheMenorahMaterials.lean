import VerifiedTalmud.Catalog
/-! 28b:4. Index the eight materials in source order from zero and hold the other requirements fixed. Only the three between silver and wood distinguish the opinions. Of the five materials with a common verdict, more are rejected by both positions than accepted by both. -/
namespace Talmud.YosefAndTheMenorahMaterials
open Catalog

def words : List String := ["תני", "רב", "פפא", "בריה", "דרב", "חנין", "קמיה", "דרב", "יוסף", "מנורה", "היתה", "באה", "מן", "העשת", "מן", "הזהב", "עשאה", "של", "כסף", "כשרה", "של", "בעץ", "ושל", "אבר", "ושל", "גיסטרון", "רבי", "פוסל", "ור'", "יוסי", "ברבי", "יהודה", "מכשיר", "של", "עץ", "ושל", "עצם", "ושל", "זכוכית", "דברי", "הכל", "פסולה"]

def fit (broad : Bool) (i : Nat) := decide (i < 2) || (broad && decide (i < 5))

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 7).take 2 = ["דרב", "יוסף"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 29).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 14).take 2 = ["מן", "הזהב"] ∧
     (words.drop 17).take 3 = ["של", "כסף", "כשרה"] ∧
     (words.drop 20).take 6 = ["של", "בעץ", "ושל", "אבר", "ושל", "גיסטרון"] ∧
     (words.drop 29).take 4 = ["יוסי", "ברבי", "יהודה", "מכשיר"]) ∧
    (((List.range 8).filter fun i => fit false i != fit true i) = [2,3,4]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 33).take 6 = ["של", "עץ", "ושל", "עצם", "ושל", "זכוכית"] ∧
     (words.drop 39).take 3 = ["דברי", "הכל", "פסולה"]) ∧
    (let l := List.range 8; (l.filter fun i => !fit true i && !fit false i).length > (l.filter fun i => fit false i && fit true i).length ∧ (l.filter fun i => fit false i == fit true i).length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YosefAndTheMenorahMaterials
