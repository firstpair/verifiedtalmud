import VerifiedTalmud.Catalog
/-! 14a:1–2. Wicked; sailors righteous. Some each. -/
namespace Talmud.CamelRidersAndSailors
open Catalog

def paragraph1 : List String := ["רוכבי", "גמלים", "אסורין", "לאכול", "בתרומה", "תניא", "נמי", "הכי", "רוכבי", "גמלים", "כולם", "רשעים", "הספנים", "כולם", "צדיקים"]
def paragraph2 : List String := ["החמרים", "מהן", "רשעים", "מהן", "צדיקים", "איכא", "דאמרי", "הא", "דמכף", "הא", "דלא", "מכף", "ואיכא", "דאמרי", "הא", "דמטרטין", "הא", "דלא", "מטרטין"]

def words : List String := paragraph1 ++ paragraph2
abbrev righteous4124 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 7 = ["רוכבי", "גמלים", "כולם", "רשעים", "הספנים", "כולם", "צדיקים"]) ∧
    (righteous4124 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["החמרים", "מהן", "רשעים", "מהן", "צדיקים"]) ∧
    (righteous4124 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CamelRidersAndSailors
