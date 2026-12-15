import VerifiedTalmud.Catalog
/-! 87b:15. Use the contrast in the aligned explanation. Wound denotes the case without diminution of value. Assume diminution is required for the question about the father’s entitlement. Leave its resolution open. -/
namespace Talmud.TheLimitOfElazarsCompensationQuestion
open Catalog

def words : List String := ["פציעה", "ס\"ד", "אפילו", "רבי", "אלעזר", "לא", "קמיבעיא", "ליה", "אלא", "חבלה"]

inductive Claim where | wound | injury deriving DecidableEq
abbrev reducesValue (c : Claim) := c = .injury

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 2 = ["פציעה", "ס\"ד"]) ∧
    (¬ reducesValue .wound) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Claim) (asked : Claim → Prop) (scope : ∀ x, asked x → reducesValue x) (h : asked c) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 2).take 8 = ["אפילו", "רבי", "אלעזר", "לא", "קמיבעיא", "ליה", "אלא", "חבלה"]) ∧
    (c = .injury) := by
  refine ⟨by decide, ?_⟩
  exact scope c h

end Talmud.TheLimitOfElazarsCompensationQuestion
