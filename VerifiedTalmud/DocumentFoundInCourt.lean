import VerifiedTalmud.Catalog
/-! 18b:13–14. Rabba reads the mishna as speaking of a document found in court, which is like a place where caravans are common: if two men named Yosef ben Shimon are known it is not returned, otherwise it is. The flags mark Rabba’s view, common caravans and two known namesakes. Rabbi Zeira says the mishna does not speak of a document found in court but outside; in a place where caravans are common it is not returned, whether or not namesakes are known. -/
namespace Talmud.DocumentFoundInCourt
open Catalog

def paragraph13 : List String := ["רבה", "סבר", "דקתני", "כל", "מעשה", "ב\"ד", "הרי", "זה", "יחזיר", "דאשתכח", "בב\"ד", "עסקינן", "וב\"ד", "כמקום", "שהשיירות", "מצויות", "והוא", "שהוחזקו", "לא", "יחזיר", "לא", "הוחזקו", "יחזיר"]
def paragraph14 : List String := ["ורבי", "זירא", "אמר", "לך", "מי", "קתני", "כל", "מעשה", "ב\"ד", "שנמצאו", "בב\"ד", "כל", "מעשה", "ב\"ד", "יחזיר", "קתני", "ולעולם", "דאשתכח", "אבראי"]

def words : List String := paragraph13 ++ paragraph14
abbrev returned (rabbaView caravans twoEstablished : Bool) : Bool := if rabbaView then !twoEstablished else !caravans && !twoEstablished

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["רבה", "סבר"]) else
  if p = «rav-zera» then decide ((words.drop 23).take 2 = ["ורבי", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 16).take 7 = ["והוא", "שהוחזקו", "לא", "יחזיר", "לא", "הוחזקו", "יחזיר"]) ∧
    (returned true true false = true ∧ returned true true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 39).take 3 = ["ולעולם", "דאשתכח", "אבראי"]) ∧
    (returned false true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DocumentFoundInCourt
