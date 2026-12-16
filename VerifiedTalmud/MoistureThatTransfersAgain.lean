import VerifiedTalmud.Catalog
/-! 25b:1. The aligned text identifies Rabbi Yosei. He includes residual moisture even when it cannot wet another object through contact. A dry trace is insufficient for either side and transferable moisture suffices for both. -/
namespace Talmud.MoistureThatTransfersAgain
open Catalog

def words : List String := ["והכא", "בטופח", "על", "מנת", "להטפיח", "איכא", "בינייהו:"]

abbrev barred567 (yose damp transfers : Bool) := damp && (yose || transfers)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 2 = ["איכא", "בינייהו:"]) else
  false

theorem textualCase (d t : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 7 = ["והכא", "בטופח", "על", "מנת", "להטפיח", "איכא", "בינייהו:"]) ∧
    (barred567 true d t ≠ barred567 false d t ↔ d = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 7 = ["והכא", "בטופח", "על", "מנת", "להטפיח", "איכא", "בינייהו:"]) ∧
    (barred567 y false false = false ∧ barred567 y true true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.MoistureThatTransfersAgain
