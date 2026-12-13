import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 9:1:8. Justinus receives contrary directions.
MODEL: the local court denies his inheritance and Resh Lakish upholds it.
Test who could belong to the first group under stable, unanimous advice.
-/
namespace Talmud.JustinusAppeal
open Catalog

def original (client : Person) (localJudge yes : Person → Prop) :=
  client = «rebbi-justinus» ∧ ∀ x, localJudge x → ¬yes x

def reviewDecision (reviewer client : Person) (yes : Person → Prop) :=
  reviewer = «rabbi-shimon-b-lakish» ∧ client = «rebbi-justinus» ∧ yes reviewer

theorem membership (group : Person → Prop) :
    (∃ advice, original «rebbi-justinus» group advice ∧
      reviewDecision «rabbi-shimon-b-lakish» «rebbi-justinus» advice) ↔
      ¬group «rabbi-shimon-b-lakish» := by
  constructor
  · rintro ⟨_,h,k⟩ x
    exact h.2 _ x k.2.2
  · intro h
    exact ⟨(· = «rabbi-shimon-b-lakish»),⟨rfl, fun x g eq => h (eq ▸ g)⟩,⟨rfl,rfl,rfl⟩⟩

theorem samePanel (group advice : Person → Prop)
    (h : original «rebbi-justinus» group advice)
    (d : reviewDecision «rabbi-shimon-b-lakish» «rebbi-justinus» advice) :
    ¬∀ x, advice x → group x :=
  fun all => (membership group).mp ⟨advice,h,d⟩ (all _ d.2.2)

theorem changingAdvice (group : Person → Prop) :
    ∃ early later, original «rebbi-justinus» group early ∧
      reviewDecision «rabbi-shimon-b-lakish» «rebbi-justinus» later ∧
      early ≠ later := by
  refine ⟨fun _ => False,fun _ => True,⟨rfl,fun _ _ => id⟩,⟨rfl,rfl,trivial⟩,?_⟩
  intro eq
  have := congrFun eq «rabbi-shimon-b-lakish»
  simp at this

end Talmud.JustinusAppeal
