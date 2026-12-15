import VerifiedTalmud.Catalog
/-! 9b:7. Compare the reported permission with the correction. For the attic ladder the disputed action is tilting. The second comparison concerns carrying a dovecote ladder rather than tilting it. The initial reading relaxes the attic case and the correction restricts the dovecote case. -/
namespace Talmud.TheDirectionOfDosasLadderDisagreement
open Catalog

def words : List String := ["איכא", "דאמרי", "אמרו", "לו", "הטוי", "סולם", "של", "עליה", "בא", "לידינו", "והתרנוהו", "אמר", "להם", "צאו", "ואסרו", "מה", "שהתרתם", "אינהו", "סבור", "מאי", "דקא", "אסר", "תנא", "קמא", "קא", "שרי", "רבי", "דוסא", "ולא", "היא", "מאי", "דקא", "שרי", "תנא", "קמא", "קא", "אסר", "רבי", "דוסא:"]

abbrev first (attic : Bool) := !attic
abbrev dosa (mistaken _attic : Bool) := mistaken

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((words.drop 26).take 2 = ["רבי", "דוסא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 4).take 7 = ["הטוי", "סולם", "של", "עליה", "בא", "לידינו", "והתרנוהו"] ∧
     (words.drop 13).take 4 = ["צאו", "ואסרו", "מה", "שהתרתם"]) ∧
    (dosa true true = true ∧ dosa false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 19).take 9 = ["מאי", "דקא", "אסר", "תנא", "קמא", "קא", "שרי", "רבי", "דוסא"] ∧
     (words.drop 30).take 9 = ["מאי", "דקא", "שרי", "תנא", "קמא", "קא", "אסר", "רבי", "דוסא:"]) ∧
    ((dosa true a ≠ first a ↔ a = true) ∧ (dosa false a ≠ first a ↔ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheDirectionOfDosasLadderDisagreement
