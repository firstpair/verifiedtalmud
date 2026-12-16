import VerifiedTalmud.Catalog
/-! 96b:6. Under the explanation being questioned, eligibility in the two cases carries from the Paschal animal to its substitute. The ineligible original supplies a counterexample to the assumption that every substitute may be offered. -/
namespace Talmud.WhyMentionThePaschalSubstitute
open Catalog

def words : List String := ["גמ׳", "ולימא", "פסח", "קרב", "ופסח", "אינו", "קרב", "הא", "קמ\"ל", "דאיכא", "תמורת", "הפסח", "דלא", "קרבה"]

abbrev offer130 (originalEligible _substitute : Bool) := originalEligible

theorem textualCase (e : Bool) :
    ((words.drop 1).take 6 = ["ולימא", "פסח", "קרב", "ופסח", "אינו", "קרב"]) ∧
    (offer130 e false = offer130 e true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    ((words.drop 9).take 5 = ["דאיכא", "תמורת", "הפסח", "דלא", "קרבה"]) ∧
    (offer130 false true = false ∧ ¬ (∀ e, offer130 e true = true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyMentionThePaschalSubstitute
