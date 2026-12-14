import VerifiedTalmud.Catalog
/-! 44a:5. The first flag says the object intensifies (mafli), the second that what it intensifies is licentiousness (leitzanuta); Rav Yehuda reads the word as both together. The number counts days. Rav Yosef teaches that it was daily, so the occasions equal the days. -/
namespace Talmud.MiflatztahExplained
open Catalog

def words : List String := ["מאי", "מפלצתה", "אמר", "רב", "יהודה", "דהוה", "מפליא", "ליצנותא", "כדתני", "רב", "יוסף", "כמין", "זכרות", "עשתה", "לה", "והיתה", "נבעלת", "לו", "בכל", "יום"]

abbrev sense (intensifies licentious : Bool) : Bool := intensifies && licentious
abbrev occasions (daily : Bool) (days : Nat) : Nat := if daily then days else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 3 = ["כדתני", "רב", "יוסף"]) else
  false

theorem textualCase (i l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 3 = ["דהוה", "מפליא", "ליצנותא"]) ∧
    (sense i l = true ↔ i = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases l <;> decide

theorem consequence (d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 15).take 5 = ["והיתה", "נבעלת", "לו", "בכל", "יום"]) ∧
    (occasions true d = d ∧ occasions false d = 0) := by
  refine ⟨by decide, ?_⟩
  simp [occasions]

end Talmud.MiflatztahExplained
