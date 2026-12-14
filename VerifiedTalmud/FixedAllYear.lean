import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11b:9. Take a year of 365 days for illustration. The first flag is set for a fixed idol; the second marks a festival day. -/
namespace Talmud.FixedAllYear
open Catalog

def words : List String := ["א\"ל", "רב", "חנן", "בר", "רב", "חסדא", "לרב", "חסדא", "מאי", "קבועין", "הן", "א\"ל", "הכי", "אמר", "אבוה", "דאימך", "קבועין", "הן", "לעולם", "תדירא", "כולה", "שתא", "פלחי", "להו"]

abbrev worshipDays (fixed : Bool) (yearDays : Nat) : Nat := if fixed then yearDays else 0
abbrev restrictedToday (fixed festivalDay : Bool) := fixed || festivalDay

def inPassage (p : Person) : Bool :=
  if p = «rav-hanan-b-rav-hisda» then decide ((words.drop 2).take 4 = ["חנן", "בר", "רב", "חסדא"]) else
  if p = «rav-chisda» then decide ((words.drop 6).take 2 = ["לרב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-hanan-b-rav-hisda» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 16).take 3 = ["קבועין", "הן", "לעולם"]) ∧
    (worshipDays true 365 = 365 ∧ worshipDays false 365 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-hanan-b-rav-hisda» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 19).take 5 = ["תדירא", "כולה", "שתא", "פלחי", "להו"]) ∧
    (restrictedToday true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FixedAllYear
