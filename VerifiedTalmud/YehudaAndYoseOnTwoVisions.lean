import VerifiedTalmud.Catalog
/-! 13b:2. The two four-word images share their opening pair of words. Their last two words differ in both positions. The speakers answer different parts of the verse. Removing the subject leaves exactly the two expressions queried, in the same order. -/
namespace Talmud.YehudaAndYoseOnTwoVisions
open Catalog

def words : List String := ["(יחזקאל", "א,", "יד)", "והחיות", "רצוא", "ושוב", "כמראה", "הבזק", "מאי", "רצוא", "ושוב", "אמר", "רב", "יהודה", "כאור", "היוצא", "מפי", "הכבשן", "מאי", "כמראה", "הבזק", "אמר", "רבי", "יוסי", "בר", "חנינא", "כאור", "היוצא", "מבין", "החרסים"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def images := [(words.drop 14).take 4, (words.drop 26).take 4].map (fun row => row.map letters)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 2 = ["רב", "יהודה"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 23).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 8).take 3 = ["מאי", "רצוא", "ושוב"] ∧
     (words.drop 18).take 3 = ["מאי", "כמראה", "הבזק"] ∧
     (words.drop 26).take 4 = ["כאור", "היוצא", "מבין", "החרסים"]) ∧
    (images.map List.length = [4,4] ∧ (images.map (fun r => r.take 2)).eraseDups.length = 1 ∧ (images.map (fun r => r[2]?)).eraseDups.length = 2 ∧ (images.map (fun r => r[3]?)).eraseDups.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 3).take 5 = ["והחיות", "רצוא", "ושוב", "כמראה", "הבזק"] ∧
     (words.drop 8).take 3 = ["מאי", "רצוא", "ושוב"] ∧
     (words.drop 18).take 3 = ["מאי", "כמראה", "הבזק"]) ∧
    (((words.drop 3).take 5).drop 1 = ((words.drop 8).take 3).drop 1 ++ ((words.drop 18).take 3).drop 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudaAndYoseOnTwoVisions
