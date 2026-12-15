import VerifiedTalmud.Catalog
/-! 17b:19–21. One might say these five die anywhere, while the offspring of a peace offering die in the Temple; the verse teaches otherwise. Not a burnt offering, which is male and cannot give birth, nor a sin offering, whose offspring are known to die; so a peace offering. The flags mark a male offering and a sin offering. -/
namespace Talmud.OffspringLeftToDie
open Catalog

def paragraph19 : List String := ["מנא", "תיתי", "הא", "כיון", "דגמרי", "חמש", "חטאות", "הנך", "מקרב", "קרבי"]
def paragraph20 : List String := ["מהו", "דתימא", "חמש", "חטאות", "מתות", "בכ\"מ", "והנך", "ימותו", "בבית", "הבחירה", "קמ\"ל"]
def paragraph21 : List String := ["אמר", "מר", "יכול", "אף", "כל", "הקדשים", "כן", "ת\"ל", "רק", "קדשיך", "ולד", "דמאן", "אי", "דעולה", "זכר", "הוא", "ולאו", "בר", "אולודי", "הוא", "ואי", "דחטאת", "גמירי", "לה", "דלמיתה", "קיימי"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev fiveSinOfferings : Nat := 5
abbrev verseCase (male sinOffering : Bool) : Bool := !male && !sinOffering

theorem textualCase  :
    ((words.drop 16).take 4 = ["והנך", "ימותו", "בבית", "הבחירה"]) ∧
    (fiveSinOfferings = 5 ∧ verseCase false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 41).take 6 = ["ואי", "דחטאת", "גמירי", "לה", "דלמיתה", "קיימי"]) ∧
    (verseCase true s = false ∧ verseCase false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OffspringLeftToDie
