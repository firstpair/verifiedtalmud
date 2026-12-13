import VerifiedTalmud.Catalog

namespace Talmud.FixedOffering
open Catalog
set_option autoImplicit false

/-! Formal comparison of the proposed verbal links. Features
are linked to the phrases as used in this passage, not a
concordance of every biblical occurrence. -/
inductive Argument where | initial | commands | bearing | full
def author : Argument → Person
  | .initial => «rav-yitzhak-b-avudimi»
  | .commands => «rav-pappa»
  | .bearing => «rav-shimi-b-ashi»
  | .full => «rav-nahman-b-yitzhak»

def linked (a : Argument) (guilt commands burden prohib : Prop) :=
  match a with
  | .initial => guilt
  | .commands => guilt ∧ commands
  | .bearing => guilt ∧ burden
  | .full => guilt ∧ commands ∧ prohib

theorem first_link (a : Argument) :
    linked a True False False False ↔ author a = «rav-yitzhak-b-avudimi» := by
  cases a <;> simp [linked,author] <;> decide

theorem refinement (g c b p : Prop) :
    linked .commands g c b p ∧ ¬linked .full g c b p ↔ g ∧ c ∧ ¬p := by
  simp [linked]
  grind

theorem rival (a : Argument) :
    (linked a True False True False ∧ ¬linked a True True False True) ↔
      author a = «rav-shimi-b-ashi» := by
  cases a <;> simp [linked,author] <;> decide

theorem excludes (a : Argument) :
    (∀ g c b p, linked a g c b p → p) ↔ author a = «rav-nahman-b-yitzhak» := by
  cases a
  · exact iff_of_false (fun h => h True True True False trivial) (by decide)
  · exact iff_of_false (fun h => h True True True False ⟨trivial,trivial⟩) (by decide)
  · exact iff_of_false (fun h => h True True True False ⟨trivial,trivial⟩) (by decide)
  · exact iff_of_true (fun _ _ _ _ h => h.2.2) rfl

theorem indistinguishable (candidates : Argument → Prop)
    (h : ∀ a, candidates a → a = .commands ∨ a = .full)
    (g c b p : Prop) (link : g → c → p) :
    ∀ a, candidates a → (linked a g c b p ↔ g ∧ c) := by
  intro a k
  rcases h a k with rfl | rfl
  · rfl
  · simp [linked]
    grind

end Talmud.FixedOffering
