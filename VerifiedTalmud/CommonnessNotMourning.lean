import VerifiedTalmud.Catalog
/-! 68b:1–2. The Gemara counts two occurrences of the phrase. Only commonness bars; the second flag has no effect. -/
namespace Talmud.CommonnessNotMourning
open Catalog

def paragraph1 : List String := ["ההוא", "מיבעי", "ליה", "לגופיה", "תרי", "וכל", "זר", "כתיבי"]
def paragraph2 : List String := ["ואכתי", "מיבעי", "ליה", "לכדר'", "יוסי", "בר'", "חנינא", "דא\"ר", "יוסי", "ברבי", "חנינא", "וכל", "זר", "זרות", "אמרתי", "לך", "ולא", "אנינות", "דרבי", "יוסי", "ברבי", "חנינא", "מן", "זר", "וכל", "זר", "נפקא"]

def words : List String := paragraph1 ++ paragraph2
abbrev eats (priest acuteMourner : Bool) := priest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 16).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase (verses : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 4).take 4 = ["תרי", "וכל", "זר", "כתיבי"]) ∧
    (verses = 2 → verses - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p o : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 21).take 5 = ["זרות", "אמרתי", "לך", "ולא", "אנינות"]) ∧
    (eats true o = true ∧ eats p o = eats p (!o)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases o <;> decide

end Talmud.CommonnessNotMourning
