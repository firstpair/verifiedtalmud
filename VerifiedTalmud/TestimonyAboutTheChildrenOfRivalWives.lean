import VerifiedTalmud.Catalog
/-! 16a:1. Rabbi Yehoshua’s response begins on 15b. The aligned testimony invokes descendants who served as High Priests. Assuming eligibility of a witness example, universal disqualification is impossible. Distinguish the scope of the example from the scope of the testimony. A mixed model has one eligible and one ineligible descendant. This illustrates the limits of example-based inference. -/
namespace Talmud.TestimonyAboutTheChildrenOfRivalWives
open Catalog

def words : List String := ["בני", "צרות", "אני", "מעיד", "לכם"]

abbrev unfit938 (child disqualified : Nat → Prop) := ∀ p, child p → disqualified p

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 3 = ["אני", "מעיד", "לכם"]) else
  false

theorem textualCase (child disqualified : Nat → Prop) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 5 = ["בני", "צרות", "אני", "מעיד", "לכם"]) ∧
    ((∃ p, child p ∧ ¬ disqualified p) → ¬ unfit938 child disqualified) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨p,h,ok⟩ allP
  exact ok (allP p h)

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 2 = ["בני", "צרות"]) ∧
    (∃ bad : Nat → Prop, ¬ bad 0 ∧ bad 1 ∧ ¬ (∀ p, ¬ bad p)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun p => p = 1, by decide, rfl, fun h => h 1 rfl⟩

end Talmud.TestimonyAboutTheChildrenOfRivalWives
