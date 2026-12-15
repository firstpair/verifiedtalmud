import VerifiedTalmud.Catalog
/-! 12b:1. The first flag says the animal is consecrated, the second that blood was let from it. Benefit from the blood is forbidden. The first flag is Rav’s view, the second that the animal is consecrated. On Rav’s view one is liable for misusing it. -/
namespace Talmud.BloodLetFromAConsecratedAnimal
open Catalog

def words : List String := ["דאמר", "רב", "המקיז", "דם", "לבהמת", "קדשים", "אסור", "בהנאה", "ומועלין", "בו"]

abbrev benefitForbidden (consecrated letBlood : Bool) : Bool := consecrated && letBlood
abbrev misuseLiable (ravView consecrated : Bool) : Bool := ravView && consecrated

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["דאמר", "רב"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 6 = ["המקיז", "דם", "לבהמת", "קדשים", "אסור", "בהנאה"]) ∧
    (benefitForbidden true l = l ∧ benefitForbidden false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 8).take 2 = ["ומועלין", "בו"]) ∧
    (misuseLiable true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BloodLetFromAConsecratedAnimal
