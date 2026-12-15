import VerifiedTalmud.Catalog
/-! 33a:14. Outcome 1 is “done, and he pays”, 2 “the ruling is reversed”, 0 no error. Rav Ḥisda: the judge pays when he himself took the money and handed it over. When he did not take and hand over the money himself, the ruling is reversed; without an error nothing happens either way. -/
namespace Talmud.JudgeWhoTookAndGaveByHand
open Catalog

def words : List String := ["רב", "חסדא", "אמר", "כאן", "שנטל", "ונתן", "ביד", "כאן", "שלא", "נטל", "ונתן", "ביד"]

abbrev outcome (tookByHand erred : Bool) : Nat := if !erred then 0 else if tookByHand then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 4 = ["כאן", "שנטל", "ונתן", "ביד"]) ∧
    (outcome true true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 7).take 5 = ["כאן", "שלא", "נטל", "ונתן", "ביד"]) ∧
    (outcome false true = 2 ∧ outcome t false = 0) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.JudgeWhoTookAndGaveByHand
