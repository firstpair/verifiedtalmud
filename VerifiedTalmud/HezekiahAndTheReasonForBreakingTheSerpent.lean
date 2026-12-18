import VerifiedTalmud.Catalog
/-! 44a:8. The aligned reply names Hezekiah. Assume as in 44a:7 that the object was not legally forbidden. The danger of people following it supplies an independent preventive reason. Either a duty or a preventive reason can account for intervention. Thus the example alone cannot settle what a duty would require. -/
namespace Talmud.HezekiahAndTheReasonForBreakingTheSerpent
open Catalog

def words : List String := ["אלא", "כיון", "דחזא", "דקא", "טעו", "ישראל", "בתריה", "עמד", "וכיתתו"]

abbrev act1615 (obligation danger : Bool) := obligation || danger
def inPassage (p : Person) : Bool := [«hezekiah»].contains p

theorem textualCase (d : Bool) :
    (inPassage «hezekiah» = true ∧
     (words.drop 0).take 9 = ["אלא", "כיון", "דחזא", "דקא", "טעו", "ישראל", "בתריה", "עמד", "וכיתתו"]) ∧
    (act1615 false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «hezekiah» = true ∧
     (words.drop 7).take 2 = ["עמד", "וכיתתו"]) ∧
    (¬ (∀ o d : Bool, act1615 o d = true → o = true)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact Bool.false_ne_true (h false true rfl)

end Talmud.HezekiahAndTheReasonForBreakingTheSerpent
