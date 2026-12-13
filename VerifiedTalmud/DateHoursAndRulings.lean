import VerifiedTalmud.Catalog
/-! 10b:13. Among the four listed times only the afternoon is described negatively. Noon and the two outer times are grouped by a favorable description. At noon the favorable description and Rav’s restriction on issuing a ruling after eating dates both apply under the unqualified formulation. -/
namespace Talmud.DateHoursAndRulings
open Catalog

def words : List String := ["ואמר", "רב", "חנא", "בגדתאה", "תמרי", "משחנן", "משבען", "משלשלן", "מאשרן", "ולא", "מפנקן", "אמר", "רב", "אכל", "תמרים", "אל", "יורה", "מיתיבי", "תמרים", "שחרית", "וערבית", "יפות", "במנחה", "רעות", "בצהרים", "אין", "כמותן", "ומבטלות", "שלשה", "דברים", "מחשבה", "רעה", "וחולי", "מעים", "ותחתוניות"]

inductive Hour where | morning | noon | afternoon | evening deriving DecidableEq
def favorable (t : Hour) := t ≠ .afternoon
def barred (ateDates : Bool) (_t : Hour) := ateDates

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "אכל"]) else
  false

theorem textualCase (h : Hour) :
    (inPassage «rav» = true ∧
     (words.drop 18).take 9 = ["תמרים", "שחרית", "וערבית", "יפות", "במנחה", "רעות", "בצהרים", "אין", "כמותן"]) ∧
    (favorable h ↔ h = .morning ∨ h = .evening ∨ h = .noon) := by
  refine ⟨by decide, ?_⟩
  cases h <;> unfold favorable <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 11).take 6 = ["אמר", "רב", "אכל", "תמרים", "אל", "יורה"] ∧
     (words.drop 24).take 3 = ["בצהרים", "אין", "כמותן"]) ∧
    (favorable .noon ∧ barred true .noon = true) := by
  refine ⟨by decide, ?_⟩
  unfold favorable barred
  decide

end Talmud.DateHoursAndRulings
