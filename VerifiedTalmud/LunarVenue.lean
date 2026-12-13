import VerifiedTalmud.Catalog

namespace Talmud.LunarVenue
open Catalog
set_option autoImplicit false

/- A comparison of the two venues in the reported incident only. -/
def answer (decree respondent : Person) (court judge : Nat) (f : Bool → Nat) :=
  decree = «rabban-yochanan-b-zakkai» ∧ respondent = «amemar» ∧
    f true = court ∧ f false = judge

theorem same_destination (a b : Nat) (f : Bool → Nat)
    (h : answer «rabban-yochanan-b-zakkai» «amemar» a b f) :
    (∃ x, ∀ k, f k = x) ↔ a = b := by
  obtain ⟨_,_,rfl,rfl⟩ := h
  constructor
  · rintro ⟨x,e⟩
    exact (e true).trans (e false).symm
  · intro he
    refine ⟨f false,?_⟩
    intro k
    cases k <;> simp [he]

theorem fixed_court (a b c : Nat) (f g : Bool → Nat)
    (h : answer «rabban-yochanan-b-zakkai» «amemar» a b f)
    (k : answer «rabban-yochanan-b-zakkai» «amemar» a c g) :
    f true = g true ∧ (f false ≠ g false ↔ b ≠ c) := by
  obtain ⟨_,_,ha,hb⟩ := h
  obtain ⟨_,_,ka,kc⟩ := k
  simp [ha,hb,ka,kc]

theorem separating_incident (a b : Nat) (h : a ≠ b) :
    ∃ f, answer «rabban-yochanan-b-zakkai» «amemar» a b f ∧ f false ≠ a :=
  ⟨fun lunar => if lunar then a else b,⟨rfl,rfl,rfl,rfl⟩,Ne.symm h⟩

end Talmud.LunarVenue
