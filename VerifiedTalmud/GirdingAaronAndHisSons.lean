import VerifiedTalmud.Catalog
/-! 6a:3. Compare Aaron’s belt and the first belt for his sons in a discrete sequence of acts. A consecutive phase still has a strict order. Taking “together” as no intervening dressing step, prove the converse under Aaron’s precedence. The sequence numbers need not be simultaneous clock times. -/
namespace Talmud.GirdingAaronAndHisSons
open Catalog

def words : List String := ["ויחגור", "אותו", "אבנט", "ויחגור", "אותם", "למה", "לי", "שמע", "מינה", "אהרן", "ואח\"כ", "בניו", "ובבת", "אחת", "מי", "משכחת", "לה", "לא", "צריכא", "דאקדים"]

def consecutive (a b : Nat) := b = a + 1
def betweenSteps (a b : Nat) := ∃ step, a < step ∧ step < b

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 9).take 1 = ["אהרן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «aaron» = true ∧
     (words.drop 0).take 7 = ["ויחגור", "אותו", "אבנט", "ויחגור", "אותם", "למה", "לי"] ∧
     (words.drop 7).take 5 = ["שמע", "מינה", "אהרן", "ואח\"כ", "בניו"]) ∧
    (consecutive a b → a < b ∧ ¬ betweenSteps a b) := by
  refine ⟨by decide, ?_⟩
  unfold consecutive betweenSteps
  rintro h
  refine ⟨by omega, ?_⟩
  rintro ⟨n, hn⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «aaron» = true ∧
     (words.drop 12).take 8 = ["ובבת", "אחת", "מי", "משכחת", "לה", "לא", "צריכא", "דאקדים"]) ∧
    (a < b → ¬ betweenSteps a b → consecutive a b) := by
  refine ⟨by decide, ?_⟩
  intro hab h
  unfold consecutive
  have key : ¬ (a+1 < b) := fun hx => h ⟨a+1, by omega, hx⟩
  omega

end Talmud.GirdingAaronAndHisSons
