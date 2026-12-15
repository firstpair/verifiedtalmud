import VerifiedTalmud.Catalog
/-! 116a:1. Assume the granddaughter represents a deceased son. Limit competing heirs to other sons and compare each claimant separately. Use surviving sons as the counterexample to the proposed comparison. -/
namespace Talmud.InheritanceThroughTheSonsBranch
open Catalog

def words : List String := ["ולא", "תהא", "תורה", "שלמה", "שלנו", "כשיחה", "בטלה", "שלכם", "מה", "לבת", "בנו", "שכן", "יפה", "כחה", "במקום", "האחין", "תאמר", "בבתו", "שהורע", "כחה", "במקום", "אחין", "ונצחום", "ואותו", "היום", "עשאוהו", "יום", "טוב"]

inductive Claim where | daughter | sonsDaughter deriving DecidableEq
abbrev shares (claim : Claim) (sonsRemain : Bool) := claim = .sonsDaughter ∨ sonsRemain = false

theorem textualCase (s : Bool) :
    ((words.drop 8).take 8 = ["מה", "לבת", "בנו", "שכן", "יפה", "כחה", "במקום", "האחין"]) ∧
    ((shares .sonsDaughter s ∧ ¬ shares .daughter s) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 16).take 6 = ["תאמר", "בבתו", "שהורע", "כחה", "במקום", "אחין"]) ∧
    (¬ (∀ s, shares .sonsDaughter s → shares .daughter s)) := by
  refine ⟨by decide, ?_⟩
  intro h; have a := h true (Or.inl rfl); cases a <;> contradiction

end Talmud.InheritanceThroughTheSonsBranch
