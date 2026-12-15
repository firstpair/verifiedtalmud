import VerifiedTalmud.Catalog
/-! 42b:1–3. The lenient reading relaxes the primary vessel rule. The strict reading limits secondary vessels. Sharp denotes the stated vinegar or brine exception. Require permission in a primary vessel without the exception and prohibition there with the exception. -/
namespace Talmud.SpicesAndTheScopeOfYehudasException
open Catalog

def paragraph1 : List String := ["אבל", "נותן", "הוא", "לתוך", "הקערה", "או", "לתוך", "התמחוי", "רבי", "יהודה", "אומר", "לכל", "הוא", "נותן", "חוץ", "מדבר", "שיש", "בו", "חומץ", "וציר:"]
def paragraph2 : List String := ["גמ׳", "איבעיא", "להו", "רבי", "יהודה", "ארישא", "קאי", "ולקולא", "או", "דילמא", "אסיפא", "קאי", "ולחומרא"]
def paragraph3 : List String := ["ת\"ש", "דתניא", "רבי", "יהודה", "אומר", "לכל", "אילפסין", "הוא", "נותן", "לכל", "הקדירות", "רותחות", "הוא", "נותן", "חוץ", "מדבר", "שיש", "בו", "חומץ", "וציר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev permitted (lenient primary sharp : Bool) := if lenient then !primary || !sharp else !primary && !sharp

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 8 = ["אבל", "נותן", "הוא", "לתוך", "הקערה", "או", "לתוך", "התמחוי"] ∧
     (words.drop 23).take 10 = ["רבי", "יהודה", "ארישא", "קאי", "ולקולא", "או", "דילמא", "אסיפא", "קאי", "ולחומרא"]) ∧
    (permitted true p s ≠ permitted false p s ↔ p ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 42).take 11 = ["לכל", "הקדירות", "רותחות", "הוא", "נותן", "חוץ", "מדבר", "שיש", "בו", "חומץ", "וציר"]) ∧
    ((permitted l true false = true ∧ permitted l true true = false) ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SpicesAndTheScopeOfYehudasException
