import VerifiedTalmud.Catalog
/-! 24b:16. His proposed ground requires readiness. The objection denies readiness regardless of the separate vessel argument. The second coordinate records the consecrating effect ascribed to a service vessel. That ground can be invoked even if the first premise fails. -/
namespace Talmud.TheReadinessPremiseAndTheVessel
open Catalog

def words : List String := ["אימר", "דאמר", "ר\"ש", "במידי", "דעומד", "ליזרק", "אבל", "האי", "אין", "עומד", "ליזרק", "אמרי", "במערבא", "קסבר", "ר'", "יוסי", "כלי", "שרת", "מקדשין", "בו", "את", "הפסול", "בתחלה", "ליקרב:"]

abbrev grounds (ready vessel : Bool) := (ready,vessel)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["ר\"ש"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 14).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 8 = ["במידי", "דעומד", "ליזרק", "אבל", "האי", "אין", "עומד", "ליזרק"]) ∧
    ((grounds false v).1 = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 11).take 2 = ["אמרי", "במערבא"] ∧
     (words.drop 16).take 8 = ["כלי", "שרת", "מקדשין", "בו", "את", "הפסול", "בתחלה", "ליקרב:"]) ∧
    (grounds false true = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheReadinessPremiseAndTheVessel
