import VerifiedTalmud.Catalog
/-! 29b:2. The first flag says the mishna says “wick of the garment”, the second that it says “wick made from a garment”. The first wording means the wick is still a garment, which only Rabbi Yehoshua’s view needs. Had the mishna said “a wick from a garment”, the wick would no longer be a garment. -/
namespace Talmud.WickOfTheGarmentStillAGarment
open Catalog

def words : List String := ["והדר", "ביה", "ר\"ע", "לגביה", "דר'", "יהושע", "ממאי", "אמר", "רבא", "מדקתני", "פתילת", "הבגד", "מאי", "איריא", "דתני", "פתילת", "הבגד", "ליתני", "פתילה", "של", "בגד", "מאי", "פתילת", "הבגד", "דעדיין", "בגד", "הוא:"]

abbrev stillGarment (ofTheGarment fromGarment : Bool) : Bool := ofTheGarment && !fromGarment

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["והדר", "ביה", "ר\"ע"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 3).take 3 = ["לגביה", "דר'", "יהושע"]) else
  if p = «rava» then decide ((words.drop 7).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 3 = ["מדקתני", "פתילת", "הבגד"]) ∧
    (stillGarment true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 4 = ["ליתני", "פתילה", "של", "בגד"]) ∧
    (stillGarment w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WickOfTheGarmentStillAGarment
