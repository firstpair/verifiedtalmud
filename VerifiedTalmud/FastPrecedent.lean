import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 3:4:3. Yohanan prays twenty-four but tells students not to infer a rule. Reports from Joshua ben Levi deny public-fast status to the Ninth of Av.
MODEL: An observed practice supports the inference only with an additional bridge making the practice decisive.
-/
namespace Talmud.FastPrecedent
open Catalog

def observation (actor : Person) (said24 authorized : Prop) :=
  actor = «rabbi-yochanan-b-napacha» ∧ said24 ∧ ¬ authorized

def classification (v : Person) (publicFast : Prop) :=
  v = «rabbi-yehoshua-b-levi» ∧ ¬ publicFast

theorem counterexample (p a f : Prop) (o : observation «rabbi-yochanan-b-napacha» p a)
    (c : classification «rabbi-yehoshua-b-levi» f) : ¬ (p → f) ∧ (p ∧ a → f) := by
  unfold observation at o
  unfold classification at c
  grind

theorem openStatus (f : Prop) :
    ∃ p a, observation «rabbi-yochanan-b-napacha» p a ∧ (p ∧ a → f) := by
  exact ⟨True,False,by simp [observation]⟩

theorem coexist :
    ∃ p a f, observation «rabbi-yochanan-b-napacha» p a ∧ classification «rabbi-yehoshua-b-levi» f := by
  exact ⟨True,False,False,by simp [observation,classification]⟩

end Talmud.FastPrecedent
