import VerifiedTalmud.Catalog
/-! 11b:1. Index parts by natural numbers and fix the declared leg. The opening exposition restricts the immediate consecration to that part. The following discussion of sale is a separate question. Take an animal with a second part distinct from the designated leg. That part witnesses the failure of universal extension under this interpretation. -/
namespace Talmud.TheConsecratedLegAndTheWhole
open Catalog

def words : List String := ["תנו", "רבנן", "יכול", "האומר", "רגלה", "של", "זו", "עולה", "תהא", "כולה", "עולה", "ת\"ל", "(ויקרא", "כז,", "ט)", "כל", "אשר", "יתן", "ממנו", "לה", "יהיה", "קדש", "ממנו", "לה'", "ולא", "כולו", "לה'"]

abbrev limb934 (leg part : Nat) := part = leg

theorem textualCase (leg part : Nat) :
    ((words.drop 4).take 4 = ["רגלה", "של", "זו", "עולה"] ∧
     (words.drop 22).take 5 = ["ממנו", "לה'", "ולא", "כולו", "לה'"]) ∧
    (limb934 leg leg ∧ (part ≠ leg → ¬ limb934 leg part)) := by
  refine ⟨by decide, ?_⟩
  unfold limb934
  omega

theorem consequence (other leg : Nat) :
    ((words.drop 15).take 7 = ["כל", "אשר", "יתן", "ממנו", "לה", "יהיה", "קדש"]) ∧
    (other ≠ leg → ¬ (∀ p, p = leg ∨ p = other → limb934 leg p)) := by
  refine ⟨by decide, ?_⟩
  intro ne allParts
  exact ne (allParts other (Or.inr rfl))

end Talmud.TheConsecratedLegAndTheWhole
