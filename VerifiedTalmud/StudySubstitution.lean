import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 1:7:6. Abbahu cites the priority of study to his son. The Caesarean sages qualify it by whether someone else will perform the act.
MODEL: for one pending task a person in the available set will actually act if needed. Simultaneous withdrawal is a test of the local rule.
-/
namespace Talmud.StudySubstitution
open Catalog

def sent (teacher student : Person) :=
  teacher = «rabbi-abahu» ∧ student = «rebbi-hananiah-b-rebbi-abbahu»

def defer (student : Person) (acts : Person → Prop) :=
  ∃ p, acts p ∧ p ≠ student

theorem necessary (acts : Person → Prop) (s : Person)
    (trip : sent «rabbi-abahu» s) (own : acts s) :
    ¬defer s acts ↔ ∀ p, acts p ↔ p = «rebbi-hananiah-b-rebbi-abbahu» := by
  unfold sent at trip
  unfold defer
  grind

theorem monotone (a b : Person → Prop) (s : Person)
    (h : ∀ p, a p → b p) (h₁ : defer s a) : defer s b := by
  obtain ⟨p,hp,k⟩ := h₁
  exact ⟨p,h p hp,k⟩

theorem simultaneous (p : Person) (other : p ≠ «rebbi-hananiah-b-rebbi-abbahu») :
    let s := «rebbi-hananiah-b-rebbi-abbahu»
    ∃ acts : Person → Prop, acts s ∧ acts p ∧
      (∀ x, acts x → defer x acts) ∧
      (∀ x, ¬defer x (fun y => acts y ∧ ¬defer y acts)) := by
  intro s
  let a := fun x => x=s ∨ x=p
  have h : ∀ x, a x → defer x a := by
    rintro x (rfl|rfl)
    · exact ⟨p,Or.inr rfl,other⟩
    · exact ⟨s,Or.inl rfl,Ne.symm other⟩
  exact ⟨a,Or.inl rfl,Or.inr rfl,h,fun _ ⟨x,hx,_⟩ => hx.2 (h x hx.1)⟩

end Talmud.StudySubstitution
