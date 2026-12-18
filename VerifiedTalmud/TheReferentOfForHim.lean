import VerifiedTalmud.Catalog
/-! 44b:11. Paragraph 10 names Shimon, and the aligned translation carries his argument into this paragraph. This is a necessary condition under his reading, with no claim that it suffices. Use equality of persons in the interpretive condition. The question here concerns the human comparison in the preceding argument. -/
namespace Talmud.TheReferentOfForHim
open Catalog

def words : List String := ["ובעלים", "גופייהו", "מנלן", "דאמר", "קרא", "(דברים", "יט,", "יא)", "וארב", "לו", "וקם", "עליו", "עד", "שיתכוין", "לו"]

abbrev same1249 {α : Type} (intended actual : α) := intended = actual

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 12).take 3 = ["עד", "שיתכוין", "לו"]) else
  false

theorem textualCase {α : Type} (i a : α) (liable : Prop) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 7 = ["וארב", "לו", "וקם", "עליו", "עד", "שיתכוין", "לו"]) ∧
    ((liable → same1249 i a) → i ≠ a → ¬ liable) := by
  refine ⟨by decide, ?_⟩
  intro h ne l
  exact ne (h l)

theorem consequence {α : Type} (i a b : α) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 3 = ["ובעלים", "גופייהו", "מנלן"] ∧
     (words.drop 12).take 3 = ["עד", "שיתכוין", "לו"]) ∧
    (same1249 i a → same1249 i b → a = b) := by
  refine ⟨by decide, ?_⟩
  intro ha hb
  exact Eq.trans (Eq.symm ha) hb

end Talmud.TheReferentOfForHim
