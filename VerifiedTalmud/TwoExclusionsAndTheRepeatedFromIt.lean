import VerifiedTalmud.Catalog
/-! 71a:3–4. Use the two independent grounds for exclusion from the paschal meal. Order the report from transmitter to source without importing the later exposition. -/
namespace Talmud.TwoExclusionsAndTheRepeatedFromIt
open Catalog

def paragraph3 : List String := ["ואיצטריך", "למכתב", "ערל", "ואיצטריך", "למכתב", "כל", "בן", "נכר", "דאי", "כתב", "רחמנא", "ערל", "משום", "דמאיס", "אבל", "בן", "נכר", "דלא", "מאיס", "אימא", "לא", "ואי", "כתב", "רחמנא", "כל", "בן", "נכר", "משום", "דאין", "לבו", "לשמים", "אבל", "ערל", "דלבו", "לשמים", "אימא", "לא", "צריכא"]
def paragraph4 : List String := ["(שמות", "יב,", "ט)", "ממנו", "ממנו", "למה", "לי", "לכדרבה", "א\"ר", "יצחק"]

def words : List String := paragraph3 ++ paragraph4
abbrev barred (uncircumcised alienated : Bool) := uncircumcised || alienated
abbrev report := [«rabbah-b-nachmani», «rabbi-yitzhak»]

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 45).take 1 = ["לכדרבה"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 47).take 1 = ["יצחק"]) else
  false

theorem textualCase (u a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 8 = ["ואיצטריך", "למכתב", "ערל", "ואיצטריך", "למכתב", "כל", "בן", "נכר"]) ∧
    (barred u a ≠ u ↔ u = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases a <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 41).take 7 = ["ממנו", "ממנו", "למה", "לי", "לכדרבה", "א\"ר", "יצחק"]) ∧
    (report.reverse = [«rabbi-yitzhak», «rabbah-b-nachmani»] ∧ «rabbah-b-nachmani» ≠ «rabbi-yitzhak») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoExclusionsAndTheRepeatedFromIt
