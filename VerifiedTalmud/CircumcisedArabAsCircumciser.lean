import VerifiedTalmud.Catalog
/-! 27a:9–10. Verse 0 is “He must be circumcised” and verse 1 “You shall keep My covenant”. A circumcised Arab may circumcise by the first derivation but not the second. One who forbids himself benefit from the uncircumcised is forbidden from circumcised gentiles, so they count as uncircumcised. -/
namespace Talmud.CircumcisedArabAsCircumciser
open Catalog

def paragraph9 : List String := ["מאי", "בינייהו", "ערבי", "מהול", "וגבנוני", "מהול", "איכא", "בינייהו", "מאן", "דאמר", "המול", "ימול", "איכא", "ומ\"ד", "את", "בריתי", "תשמור", "ליכא"]
def paragraph10 : List String := ["ולמאן", "דאמר", "המול", "ימול", "איכא", "והתנן", "קונם", "שאני", "נהנה", "מן", "הערלים", "מותר", "בערלי", "ישראל", "ואסור", "במולי", "עובדי", "כוכבים", "אלמא", "אף", "על", "גב", "דמהילי", "כמאן", "דלא", "מהילי", "דמו"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayCircumcise (circumcised israelite : Bool) (verse : Nat) : Bool := if verse == 0 then circumcised else israelite
abbrev countsUncircumcised (circumcised israelite : Bool) : Bool := !israelite || !circumcised

theorem textualCase  :
    ((words.drop 2).take 6 = ["ערבי", "מהול", "וגבנוני", "מהול", "איכא", "בינייהו"]) ∧
    (mayCircumcise true false 0 = true ∧ mayCircumcise true false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 4 = ["ואסור", "במולי", "עובדי", "כוכבים"]) ∧
    (countsUncircumcised true false = true ∧ countsUncircumcised true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CircumcisedArabAsCircumciser
