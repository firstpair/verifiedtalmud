import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 24b:2-4. Rabbi Yosei HaGelili’s scroll analogy excludes the living and food. The Rabbis read sefer as an account.
MODEL: Only the support restriction is tested, all other document requirements held fixed. A choice of surfaces need not share one common defect.
-/
namespace Talmud.ScrollSupport
open Catalog

def usable (v : Person) (living food : Prop) :=
  v = «rabbi-yose-hagelili» ∧ ¬living ∧ ¬food

theorem pairFailure (a b c d : Prop) :
    ¬(usable «rabbi-yose-hagelili» a b ∨ usable «rabbi-yose-hagelili» c d) ↔ (a ∨ b) ∧ (c ∨ d) := by
  simp [usable]; grind

theorem mixed :
    ∃ a b c d : Prop, ¬usable «rabbi-yose-hagelili» a b ∧ ¬usable «rabbi-yose-hagelili» c d ∧ ¬(a∧c) ∧ ¬(b∧d) := by
  exact ⟨True,False,False,True,by simp [usable]⟩

end Talmud.ScrollSupport
