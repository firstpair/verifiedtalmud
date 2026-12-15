import VerifiedTalmud.Catalog
/-! 97a:1. The aligned answer denies receipt of the tradition by the dissenting teacher. Track availability of arguments only. Treat the appeal to Numbers 14 as the independent alternative offered here. -/
namespace Talmud.UnreceivedAnalogyAndThePresumptuousAscent
open Catalog

def words : List String := ["ואלא", "הא", "גמר", "גזירה", "שוה", "ג\"ש", "לא", "גמר", "אלא", "מהיכא", "הוה", "(במדבר", "יד,", "מד)", "מויעפילו", "הוה"]

inductive Basis where | analogy | ascent deriving DecidableEq
abbrev available (received : Bool) (b : Basis) := b == .ascent || received

theorem textualCase (r : Bool) :
    ((words.drop 1).take 7 = ["הא", "גמר", "גזירה", "שוה", "ג\"ש", "לא", "גמר"]) ∧
    (available r .analogy = r ∧ available r .ascent = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Basis) :
    ((words.drop 5).take 6 = ["ג\"ש", "לא", "גמר", "אלא", "מהיכא", "הוה"] ∧
     (words.drop 14).take 2 = ["מויעפילו", "הוה"]) ∧
    (available false b = true ↔ b = .ascent) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.UnreceivedAnalogyAndThePresumptuousAscent
