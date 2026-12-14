import VerifiedTalmud.Catalog
/-! 34b:24–26. Reading 1 is wine kept in its grapes since the six days of creation; reading 2 is Eden. Adam was in the Garden. Only if the Garden were Eden would he have seen it, and the verse separates them. -/
namespace Talmud.GardenApartFromEden
open Catalog

def paragraph24 : List String := ["מאי", "עין", "לא", "ראתה", "אמר", "רבי", "יהושע", "בן", "לוי", "זה", "יין", "המשומר", "בענביו", "מששת", "ימי", "בראשית", "רבי", "שמואל", "בר", "נחמני", "אמר", "זה", "עדן", "שלא", "שלטה", "בו", "עין", "כל", "בריה"]
def paragraph25 : List String := ["שמא", "תאמר", "אדם", "הראשון", "היכן", "היה", "בגן"]
def paragraph26 : List String := ["ושמא", "תאמר", "הוא", "גן", "הוא", "עדן", "תלמוד", "לומר", "(בראשית", "ב,", "י)", "ונהר", "יוצא", "מעדן", "להשקות", "את", "הגן", "גן", "לחוד", "ועדן", "לחוד:"]

def words : List String := paragraph24 ++ paragraph25 ++ paragraph26
abbrev reading (p : Person) : Nat := if p = «rabbi-yehoshua-b-levi» then 1 else if p = «rabbi-shmuel-b-nahmani» then 2 else 0
abbrev adamSawEden (inGarden gardenIsEden : Bool) := inGarden && gardenIsEden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 6).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 17).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «adam» then decide ((words.drop 31).take 2 = ["אדם", "הראשון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «adam» = true ∧
     (words.drop 9).take 7 = ["זה", "יין", "המשומר", "בענביו", "מששת", "ימי", "בראשית"] ∧
     (words.drop 21).take 8 = ["זה", "עדן", "שלא", "שלטה", "בו", "עין", "כל", "בריה"]) ∧
    (reading «rabbi-yehoshua-b-levi» = 1 ∧ reading «rabbi-shmuel-b-nahmani» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «adam» = true ∧
     (words.drop 53).take 4 = ["גן", "לחוד", "ועדן", "לחוד:"]) ∧
    ((adamSawEden true e = true ↔ e = true) ∧ adamSawEden true false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.GardenApartFromEden
