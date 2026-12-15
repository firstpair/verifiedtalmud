import VerifiedTalmud.Catalog
/-! 2b:3–5. Model the two possible overreadings in Rabbi Abbahu’s explanation of the opening wording, without deciding the actual panel size. Treat admissions and loans together and read the examples as a definition only when the general heading is present. -/
namespace Talmud.DefiningTheMonetaryCases
open Catalog

def paragraph3 : List String := ["גמ׳", "אטו", "גזילות", "וחבלות", "לאו", "דיני", "ממונות", "נינהו", "אמר", "רבי", "אבהו", "מה", "הן", "קתני", "מה", "הן", "דיני", "ממונות", "גזילות", "וחבלות", "אבל", "הודאות", "והלואות", "לא"]
def paragraph4 : List String := ["וצריכא", "דאי", "תנא", "דיני", "ממונות", "הוה", "אמינא", "דאפי'", "הודאות", "והלואות", "תנא", "גזילות", "וחבלות", "ואי", "תנא", "גזילות", "וחבלות", "ולא", "קתני", "דיני", "ממונות", "הוה", "אמינא", "הוא", "הדין", "דאפילו", "הודאות", "והלואות", "והאי", "דקתני", "גזילות", "וחבלות", "משום", "דעיקר", "ג'", "דכתיבי", "בגזילות", "וחבלות", "כתיבי"]
def paragraph5 : List String := ["גזילות", "דכתיב", "(שמות", "כב,", "ז)", "ונקרב", "בעל", "הבית", "אל", "האלהים", "חבלות", "מה", "לי", "חבל", "בגופו", "מה", "לי", "חבל", "בממונו", "תנא", "מה", "הן", "דיני", "ממונות", "גזילות", "וחבלות", "אבל", "הודאות", "והלואות", "לא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev includesLoans (general examples : Bool) := !(general && examples)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 9).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 8).take 6 = ["אמר", "רבי", "אבהו", "מה", "הן", "קתני"] ∧
     (words.drop 25).take 6 = ["דאי", "תנא", "דיני", "ממונות", "הוה", "אמינא"] ∧
     (words.drop 37).take 8 = ["ואי", "תנא", "גזילות", "וחבלות", "ולא", "קתני", "דיני", "ממונות"]) ∧
    (includesLoans g (!g) = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g e : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 82).take 11 = ["תנא", "מה", "הן", "דיני", "ממונות", "גזילות", "וחבלות", "אבל", "הודאות", "והלואות", "לא"]) ∧
    (includesLoans g e = false ↔ g = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases e <;> decide

end Talmud.DefiningTheMonetaryCases
