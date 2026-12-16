import VerifiedTalmud.Catalog
/-! 14b:1. Rabbi Meir’s speech starts on 14a. The three flags denote the listed doubts about lineage in the family, with uncertainty about priestly disqualification held fixed. The reported permission for the widow to marry into the priesthood requires the entire list to be clear. Vary the remaining doubt about servile status. -/
namespace Talmud.WhichDoubtsRemainInTheFamily
open Catalog

def words : List String := ["שמעתי", "כל", "שאין", "בה", "אחד", "מכל", "אלו", "משיאין", "לכהונה"]

abbrev fit639 (mamzer gibeonite slave : Bool) := !(mamzer || gibeonite || slave)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 1 = ["שמעתי"]) else
  false

theorem textualCase (m g s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 7 = ["שמעתי", "כל", "שאין", "בה", "אחד", "מכל", "אלו"]) ∧
    (fit639 m g s = true ↔ m = false ∧ g = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases g <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 2 = ["משיאין", "לכהונה"]) ∧
    (fit639 false false s ≠ fit639 false false false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhichDoubtsRemainInTheFamily
