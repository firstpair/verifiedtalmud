import VerifiedTalmud.Catalog
/-! 111b:1–2. Hold the personal qualifications fixed. In the first interpretation the extension to rentals of animals and tools changes coverage exactly outside the direct labor case. Yose son of Judah is introduced as the contrasting authority at 111a:20. The first view extends the listed prohibitions to both categories. Yose son of Judah qualifies rental liability in 111b:3. The proof tests the first view. -/
namespace Talmud.TheFirstViewOnWagesAndRent
open Catalog

def paragraph1 : List String := ["מאחיך", "פרט", "לאחרים", "גרך", "זה", "גר", "צדק", "בשעריך", "זה", "אוכל", "נבילות"]
def paragraph2 : List String := ["אין", "לי", "אלא", "שכר", "אדם", "מנין", "לרבות", "בהמה", "וכלים", "ת\"ל", "בארצך", "כל", "שבארצך", "וכולן", "עוברים", "בכל", "השמות", "הללו"]

def words : List String := paragraph1 ++ paragraph2
def context111ap20 : List String := ["גמ׳", "מני", "מתני'", "לא", "תנא", "קמא", "דמאחיך", "ולא", "רבי", "יוסי", "ברבי", "יהודה", "מאי", "היא", "דתניא"]
abbrev scope1901 (worker extended : Bool) := worker || extended
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((context111ap20.drop 8).take 4 = ["רבי", "יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 3 = ["מאחיך", "פרט", "לאחרים"] ∧
     (words.drop 11).take 9 = ["אין", "לי", "אלא", "שכר", "אדם", "מנין", "לרבות", "בהמה", "וכלים"]) ∧
    (scope1901 w true ≠ scope1901 w false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 21).take 3 = ["בארצך", "כל", "שבארצך"] ∧
     (words.drop 24).take 5 = ["וכולן", "עוברים", "בכל", "השמות", "הללו"]) ∧
    (scope1901 w true = scope1901 (!w) true ∧ scope1901 w false ≠ scope1901 (!w) false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheFirstViewOnWagesAndRent
