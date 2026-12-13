import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 16a:12-13. Rabbi Yehoshua distinguishes the uncontested field from a claim responding to an independently visible problem in his exchange with Rabban Gamliel.
MODEL: Track only support from a better available claim. Compare the two examples using an independent trigger for inquiry, not a general rule of witness credibility.
-/
namespace Talmud.MiggoIndependentChallenge
open Catalog

def test (v : Person) (b t : Prop) := b ∧ (v=«rabban-gamliel» ∨ v=«rabbi-yehoshua-b-hananyah» ∧ ¬t)

theorem criterion (b t : Prop) :
    test «rabban-gamliel» b t ∧ ¬test «rabbi-yehoshua-b-hananyah» b t ↔ b ∧ t := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«rabban-gamliel»] at * <;> grind

theorem boundary (b t : Prop) (h : ¬test «rabbi-yehoshua-b-hananyah» b t) :
    test «rabbi-yehoshua-b-hananyah» b False ↔ test «rabban-gamliel» b t ∧ t := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«rabban-gamliel»] at * <;> grind

end Talmud.MiggoIndependentChallenge
