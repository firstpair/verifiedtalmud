import VerifiedTalmud.Catalog
/-! 170a:9–10. The first flag marks the view that requires certification even after the writer admits the document. Without an admission both views require it, so the views part only when he admits. True records that certification is still required. Rabban Shimon ben Gamliel is taken as the father of Rabbi Yehuda HaNasi, his disputant here. -/
namespace Talmud.AdmittedDeedCertification
open Catalog

def paragraph9 : List String := ["ואיבעית", "אימא", "במודה", "בשטר", "שכתבו", "צריך", "לקיימו", "קא", "מיפלגי"]
def paragraph10 : List String := ["דרבי", "סבר", "מודה", "בשטר", "שכתבו", "אין", "צריך", "לקיימו", "ורבן", "שמעון", "בן", "גמליאל", "סבר", "צריך", "לקיימו"]

def words : List String := paragraph9 ++ paragraph10
abbrev mustCertify (requiresEvenIfAdmitted admitted : Bool) := !admitted || requiresEvenIfAdmitted
abbrev requires (p : Person) : Option Bool := if p = «rabban-shimon-b-gamliel-(ii)» then some true else if p = «rabi» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 2 = ["דרבי", "סבר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 17).take 4 = ["ורבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 2).take 7 = ["במודה", "בשטר", "שכתבו", "צריך", "לקיימו", "קא", "מיפלגי"]) ∧
    (mustCertify v false = true ∧ (mustCertify v true = true ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 11).take 6 = ["מודה", "בשטר", "שכתבו", "אין", "צריך", "לקיימו"]) ∧
    (requires «rabban-shimon-b-gamliel-(ii)» = some true ∧ requires «rabi» = some false ∧ mustCertify true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdmittedDeedCertification
