import VerifiedTalmud.Catalog
/-! 34a:1. Isolate unfitness as the particular ground for rejecting the act in this discussion. The Sabbath counterexample has both personal liability and validity. It challenges the proposed explanation of the exemption. -/
namespace Talmud.ShimonAndTheSabbathCounterexample
open Catalog

def words : List String := ["ר'", "שמעון", "היא", "דאמר", "שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה", "התינח", "עבודת", "כוכבים", "ושור", "הנסקל", "אלא", "שחיטת", "שבת", "שחיטה", "ראויה", "היא", "דתנן", "השוחט", "בשבת", "וביום", "הכפורים", "אע\"פ", "שמתחייב", "בנפשו", "שחיטתו", "כשרה"]

abbrev fails58 (fit : Bool) := !fit
abbrev example58 := (true,true)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 1 = ["שמעון"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 6 = ["שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה"]) ∧
    (fails58 f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 6 = ["אלא", "שחיטת", "שבת", "שחיטה", "ראויה", "היא"] ∧
     (words.drop 26).take 5 = ["אע\"פ", "שמתחייב", "בנפשו", "שחיטתו", "כשרה"]) ∧
    (example58.1 = true ∧ fails58 example58.2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShimonAndTheSabbathCounterexample
