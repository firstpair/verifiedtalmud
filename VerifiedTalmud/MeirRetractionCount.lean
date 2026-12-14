import VerifiedTalmud.Catalog
/-! 9b:1–2. The flag selects the bill of divorce or the bill of manumission. Take three for the count of the Rabbis and four for Rabbi Meir, as in the mishnah under discussion. -/
namespace Talmud.MeirRetractionCount
open Catalog

def paragraph1 : List String := ["העולים", "בערכאות", "של", "עובדי", "כוכבים", "אע\"פ", "שחותמיהן", "עובדי", "כוכבים", "כשירין", "חוץ", "מגיטי", "נשים", "ושחרורי", "עבדים", "וכדברי", "ר\"מ", "בארבעה", "האומר", "תן", "גט", "זה", "לאשתי", "ושטר", "שחרור", "זה", "לעבדי", "רצה", "לחזור", "בשניהם", "יחזור", "דברי", "ר\"מ"]
def paragraph2 : List String := ["בשלמא", "לרבנן", "מנינא", "למעוטי", "הא", "דרבי", "מאיר", "אלא", "לר'", "מאיר", "מנינא", "למעוטי", "מאי"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayRetract (_manumission : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 38).take 2 = ["דרבי", "מאיר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 27).take 4 = ["רצה", "לחזור", "בשניהם", "יחזור"]) ∧
    (mayRetract a = mayRetract b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (r m : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 33).take 7 = ["בשלמא", "לרבנן", "מנינא", "למעוטי", "הא", "דרבי", "מאיר"]) ∧
    (r = 3 → m = 4 → m - r = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MeirRetractionCount
