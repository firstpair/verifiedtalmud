import VerifiedTalmud.Catalog
/-! 40a:13. Rabbi Yitzhak contrasts two directions with the same preposition. The general demand for respect precedes the reason introduced by the connective. Both directions occur in the reason. -/
namespace Talmud.ThePriestsAndRespectForThePublic
open Catalog

def words : List String := ["אמר", "ר'", "יצחק", "לעולם", "תהא", "אימת", "צבור", "עליך", "שהרי", "כהנים", "פניהם", "כלפי", "העם", "ואחוריהם", "כלפי", "שכינה"]

abbrev toward66 (side : String) := (words.drop (words.idxOf side + 1)).take 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 2).take 1 = ["יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 9).take 7 = ["כהנים", "פניהם", "כלפי", "העם", "ואחוריהם", "כלפי", "שכינה"]) ∧
    (toward66 "פניהם" = ["כלפי","העם"] ∧ toward66 "ואחוריהם" = ["כלפי","שכינה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 3).take 7 = ["לעולם", "תהא", "אימת", "צבור", "עליך", "שהרי", "כהנים"]) ∧
    (words.idxOf "צבור" < words.idxOf "שהרי" ∧ words.idxOf "שהרי" < words.idxOf "פניהם" ∧ words.idxOf "פניהם" < words.idxOf "ואחוריהם" ∧ words.count "כלפי" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePriestsAndRespectForThePublic
