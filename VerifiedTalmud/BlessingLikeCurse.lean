import VerifiedTalmud.Catalog
/-! 37b:12–13. Both. One blessing. -/
namespace Talmud.BlessingLikeCurse
open Catalog

def paragraph12 : List String := ["ולהקיש", "ברכה", "לקללה", "לומר", "לך", "מה", "קללה", "בלוים", "אף", "ברכה", "בלוים", "ומה", "קללה", "בקול", "רם", "אף", "ברכה", "בקול", "רם", "ומה", "קללה", "בלשון", "הקודש", "אף", "ברכה", "בלה\"ק", "ומה", "קללה", "בכלל", "ופרט", "אף", "ברכה", "בכלל", "ופרט", "ומה", "קללה", "אלו", "ואלו", "עונין", "ואומרים", "אמן", "אף", "ברכה", "אלו", "ואלו", "עונין", "ואומרים", "אמן"]
def paragraph13 : List String := ["מתני׳", "ברכת", "כהנים", "כיצד", "במדינה", "אומר", "אותה", "שלש", "ברכות", "ובמקדש", "ברכה", "אחת", "במקדש", "אומר", "את", "השם"]

def words : List String := paragraph12 ++ paragraph13
abbrev amen4471 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 6 = ["מה", "קללה", "בלוים", "אף", "ברכה", "בלוים"]) ∧
    (amen4471 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 52).take 8 = ["במדינה", "אומר", "אותה", "שלש", "ברכות", "ובמקדש", "ברכה", "אחת"]) ∧
    (amen4471 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlessingLikeCurse
