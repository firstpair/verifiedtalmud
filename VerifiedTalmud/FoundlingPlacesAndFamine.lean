import VerifiedTalmud.Catalog
/-! 73b:4–5. Places: 0 a pit of date stones, 1 a river current, 2 shallows, 3 the sides of the public domain, 4 the public domain. Ameimar counts a child found in 0, 2 and 4 as a foundling, not in 1 or 3. The flag is a famine year, false here. In famine years a found child is not a foundling. The Gemara goes on to ask which of Ameimar’s places Rava meant and leaves the question for the following lines; the model states Rava’s words for every place. -/
namespace Talmud.FoundlingPlacesAndFamine
open Catalog

def paragraph4 : List String := ["אמר", "אמימר", "האי", "פירא", "דסופלי", "יש", "בו", "משום", "אסופי", "חריפתא", "דנהרא", "אין", "בו", "משום", "אסופי", "פשרי", "יש", "בו", "משום", "אסופי", "צידי", "רשות", "הרבים", "אין", "בו", "משום", "אסופי", "רשות", "הרבים", "יש", "בו", "משום", "אסופי"]
def paragraph5 : List String := ["אמר", "רבא", "ובשני", "רעבון", "אין", "בו", "משום", "אסופי", "הא", "דרבא", "אהייא", "אילימא", "ארשות", "הרבים", "איידי", "דשני", "רעבון", "קטלא", "ליה", "ואלא", "אצידי", "רשות", "הרבים", "מאי", "איריא", "שני", "רעבון", "אפילו", "בלא", "שני", "רעבון"]

def words : List String := paragraph4 ++ paragraph5
abbrev foundling (place : Nat) (famine : Bool) : Bool := !famine && (place = 0 || place = 2 || place = 4)

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 3 = ["אמר", "אמימר", "האי"]) else
  if p = «rava» then decide ((words.drop 33).take 3 = ["אמר", "רבא", "ובשני"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["האי", "פירא", "דסופלי", "יש", "בו", "משום", "אסופי"]) ∧
    (foundling 0 f = !f ∧ foundling 1 false = false ∧ foundling 2 false = true ∧ foundling 3 false = false ∧ foundling 4 false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «amemar» = true ∧
     inPassage «rava» = true ∧
     (words.drop 35).take 6 = ["ובשני", "רעבון", "אין", "בו", "משום", "אסופי"]) ∧
    (foundling 0 true = false ∧ foundling 2 true = false ∧ foundling 4 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoundlingPlacesAndFamine
