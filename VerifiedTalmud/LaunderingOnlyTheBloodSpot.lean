import VerifiedTalmud.Catalog
/-! 94a:5–7. Flags: the place the blood sprayed, an item fit to become impure, and an item fit for laundering. Only the place of the blood is laundered. A vessel is fit for scraping, not laundering, so the third flag is false for it. -/
namespace Talmud.LaunderingOnlyTheBloodSpot
open Catalog

def paragraph5 : List String := ["אין", "טעון", "כיבוס", "כו':", "מנה\"מ", "דת\"ר", "יכול", "נתז", "על", "מקצת", "בגד", "יהא", "כל", "הבגד", "טעון", "כיבוס", "ת\"ל", "(ויקרא", "ו,", "כ)", "אשר", "יזה", "לא", "אמרתי", "לך", "אלא", "מקום", "דם", "בלבד:"]
def paragraph6 : List String := ["דבר", "שהוא", "ראוי", "לקבל", "טומאה", "[וכו']:", "סתמא", "כרבי", "יהודה"]
def paragraph7 : List String := ["ראוי", "לכיבוס", "למעוטי", "כלי", "דבר", "גרידה", "הוא:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev mustLaunder (spot susceptible launderable : Bool) := spot && susceptible && launderable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 35).take 3 = ["סתמא", "כרבי", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 6 = ["לא", "אמרתי", "לך", "אלא", "מקום", "דם"]) ∧
    (mustLaunder s true true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 38).take 6 = ["ראוי", "לכיבוס", "למעוטי", "כלי", "דבר", "גרידה"]) ∧
    (mustLaunder true true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LaunderingOnlyTheBloodSpot
