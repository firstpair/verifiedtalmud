import VerifiedTalmud.Catalog
/-! 3a:6–8. The flags mark a courtyard large enough to divide, the wish of both partners, and holy scrolls. It speaks of a courtyard too small, where both wished to divide. The transmitter is left unnamed: the catalog has two entries for Rav Assi. When both wish, they divide even a smaller courtyard. -/
namespace Talmud.DivisionWhenBothWish
open Catalog

def paragraph6 : List String := ["ואי", "היזק", "ראיה", "שמיה", "היזק", "מאי", "איריא", "רצו", "אפילו", "לא", "רצו", "נמי", "א\"ר", "אסי", "א\"ר", "יוחנן", "משנתנו", "כשאין", "בה", "דין", "חלוקה", "והוא", "דרצו"]
def paragraph7 : List String := ["מאי", "קמ\"ל", "דכי", "לית", "ביה", "דין", "חלוקה", "כי", "רצו", "פליגי", "תנינא", "אימתי", "בזמן", "שאין", "שניהם", "רוצים", "אבל", "בזמן", "ששניהם", "רוצים", "אפילו", "פחות", "מכאן", "חולקין", "אי", "מהתם", "הוה", "אמינא", "אפילו", "פחות", "מכאן", "במסיפס", "בעלמא", "קמ\"ל", "הכא", "כותל"]
def paragraph8 : List String := ["וליתני", "הא", "ולא", "ליתני", "הך", "סיפא", "איצטריכא", "ליה", "וכתבי", "הקדש", "אע\"פ", "ששניהם", "רוצים", "לא", "יחלוקו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev divide (largeEnough bothWish holyScrolls : Bool) : Bool := !holyScrolls && (largeEnough || bothWish)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 7 = ["משנתנו", "כשאין", "בה", "דין", "חלוקה", "והוא", "דרצו"]) ∧
    (divide false true h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 39).take 8 = ["אבל", "בזמן", "ששניהם", "רוצים", "אפילו", "פחות", "מכאן", "חולקין"]) ∧
    (divide l true false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DivisionWhenBothWish
