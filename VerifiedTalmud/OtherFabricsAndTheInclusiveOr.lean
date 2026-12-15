import VerifiedTalmud.Catalog
/-! 27a:1. Use handbreadths and model three by three as minimum dimensions for this route to susceptibility. Test the dimensional reading on a strip two handbreadths wide. -/
namespace Talmud.OtherFabricsAndTheInclusiveOr
open Catalog

def words : List String := ["מנא", "ליה", "נפקא", "(ויקרא", "יא,", "לב)", "מאו", "בגד", "דתניא", "בגד", "אין", "לי", "אלא", "בגד", "שלשה", "על", "שלשה", "בשאר", "בגדים", "מניין", "ת\"ל", "או", "בגד"]

abbrev includedSwatch (w h : Nat) : Prop := 3 ≤ w ∧ 3 ≤ h

theorem textualCase (n : Nat) :
    ((words.drop 14).take 9 = ["שלשה", "על", "שלשה", "בשאר", "בגדים", "מניין", "ת\"ל", "או", "בגד"]) ∧
    (includedSwatch n n ↔ 3 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold includedSwatch; omega

theorem consequence (n : Nat) :
    ((words.drop 14).take 5 = ["שלשה", "על", "שלשה", "בשאר", "בגדים"]) ∧
    (¬ includedSwatch 2 n) := by
  refine ⟨by decide, ?_⟩
  unfold includedSwatch; omega

end Talmud.OtherFabricsAndTheInclusiveOr
