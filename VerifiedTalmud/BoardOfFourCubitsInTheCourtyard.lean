import VerifiedTalmud.Catalog
/-! 77b:16–18. If the board is four by four cubits it is a separate domain, and otherwise it is part of the courtyard. side is the board’s side in cubits. People lend one place but not two, so a separate domain is not lent with the courtyard. The flag is that the husband lent her the courtyard. -/
namespace Talmud.BoardOfFourCubitsInTheCourtyard
open Catalog

def paragraph16 : List String := ["ההוא", "גברא", "דזרק", "לה", "גיטא", "לדביתהו", "הוה", "קיימא", "בחצר", "אזל", "גיטא", "נפל", "בפיסלא", "אמר", "רב", "יוסף", "חזינן", "אי", "הויא", "ארבע", "אמות", "על", "ארבע", "אמות", "פלג", "ליה", "רשותא", "לנפשיה", "ואי", "לא", "חדא", "רשותא", "היא"]
def paragraph17 : List String := ["במאי", "עסקינן", "אילימא", "בחצר", "דידה", "כי", "הוי", "ד'", "אמות", "מאי", "הוי", "אלא", "בחצר", "דידיה", "כי", "לא", "הוי", "ארבע", "אמות", "מאי", "הוי"]
def paragraph18 : List String := ["לא", "צריכא", "דאושלה", "מקום", "דחד", "מקום", "מושלי", "אינשי", "תרי", "מקומות", "לא", "מושלי", "אינשי"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev separateDomain (side : Nat) : Bool := decide (4 ≤ side)
abbrev lentPlaces (places : Nat) (lent : Bool) : Bool := lent && decide (places = 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 14).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 16).take 12 = ["חזינן", "אי", "הויא", "ארבע", "אמות", "על", "ארבע", "אמות", "פלג", "ליה", "רשותא", "לנפשיה"]) ∧
    (separateDomain (4 + s) = true ∧ separateDomain 3 = false) := by
  refine ⟨by decide, ?_⟩
  simp [separateDomain]

theorem consequence (l : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 58).take 9 = ["דחד", "מקום", "מושלי", "אינשי", "תרי", "מקומות", "לא", "מושלי", "אינשי"]) ∧
    (lentPlaces 1 l = l ∧ lentPlaces 2 true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BoardOfFourCubitsInTheCourtyard
