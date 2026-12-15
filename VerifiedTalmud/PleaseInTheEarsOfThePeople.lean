import VerifiedTalmud.Catalog
/-! 9a:29. “Please” is only an expression of request. The first flag is the word “please”; the second that the reading of Rabbi Yannai’s school is followed. Please ask the Egyptians for vessels of silver and vessels of gold. The count of vessels borrowed is modeled as silver plus gold. -/
namespace Talmud.PleaseInTheEarsOfThePeople
open Catalog

def words : List String := ["(שמות", "יא,", "ב)", "דבר", "נא", "באזני", "העם", "וגו'", "אמרי", "דבי", "ר'", "ינאי", "אין", "נא", "אלא", "לשון", "בקשה", "אמר", "ליה", "הקב\"ה", "למשה", "בבקשה", "ממך", "לך", "ואמור", "להם", "לישראל", "בבקשה", "מכם", "שאלו", "ממצרים", "כלי", "כסף", "וכלי", "זהב", "שלא", "יאמר"]

abbrev request (na : Bool) (school : Bool) : Bool := na && school
abbrev borrowVessels (silver gold : Nat) : Nat := silver + gold

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 10).take 2 = ["ר'", "ינאי"]) else
  if p = «moses» then decide ((words.drop 20).take 1 = ["למשה"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «moses» = true ∧
     (words.drop 8).take 9 = ["אמרי", "דבי", "ר'", "ינאי", "אין", "נא", "אלא", "לשון", "בקשה"]) ∧
    (request true true = true ∧ request n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s g : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «moses» = true ∧
     (words.drop 17).take 18 = ["אמר", "ליה", "הקב\"ה", "למשה", "בבקשה", "ממך", "לך", "ואמור", "להם", "לישראל", "בבקשה", "מכם", "שאלו", "ממצרים", "כלי", "כסף", "וכלי", "זהב"]) ∧
    (borrowVessels s g = s + g ∧ borrowVessels s 0 = s) := by
  refine ⟨by decide, ?_⟩
  simp [borrowVessels]

end Talmud.PleaseInTheEarsOfThePeople
