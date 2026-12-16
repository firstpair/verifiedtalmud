import VerifiedTalmud.Catalog
/-! 52b:1. The statement is introduced by Rabban Shimon ben Gamliel on 52a. In this two-site comparison animals can reach the dates among palm branches. Dates between thorns are inaccessible to animals and cannot alone justify continued consumption. -/
namespace Talmud.DatesAmongPalmBranchesAndThorns
open Catalog

def words : List String := ["אוכלין", "על", "של", "בין", "הכיפין", "ואין", "אוכלין", "על", "שבין", "השיצין"]

abbrev available781 (palm thorn : Bool) := (palm && true) || (thorn && false)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 10 = ["אוכלין", "על", "של", "בין", "הכיפין", "ואין", "אוכלין", "על", "שבין", "השיצין"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 5 = ["אוכלין", "על", "של", "בין", "הכיפין"]) ∧
    (available781 true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p t : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 5 = ["ואין", "אוכלין", "על", "שבין", "השיצין"]) ∧
    (((p || t) = true ∧ available781 p t = false) ↔ p = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

end Talmud.DatesAmongPalmBranchesAndThorns
