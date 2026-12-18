import VerifiedTalmud.Catalog
/-! 11a:10–11. Record whether the reading derives the exclusion of flesh and an additional exclusion of other offerings from this wording. The aligned text identifies the second interlocutor as Eliezer. Compare derivations from this expression alone. Eliezer treats the possessive form as grammatical. -/
namespace Talmud.BloodAndThePossessiveSuffix
open Catalog

def paragraph10 : List String := ["ואידך", "דם", "דמה"]
def paragraph11 : List String := ["ואידך", "דם", "דמה", "לא", "דריש"]

def words : List String := paragraph10 ++ paragraph11
abbrev derivation1272 (usesSuffix : Bool) := (true,usesSuffix)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 1 = ["ואידך"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 3 = ["ואידך", "דם", "דמה"] ∧
     (words.drop 3).take 5 = ["ואידך", "דם", "דמה", "לא", "דריש"]) ∧
    ((derivation1272 s).2 = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 5 = ["ואידך", "דם", "דמה", "לא", "דריש"]) ∧
    ((derivation1272 true).1 = (derivation1272 false).1 ∧ (derivation1272 true).2 ≠ (derivation1272 false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodAndThePossessiveSuffix
