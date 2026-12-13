import VerifiedTalmud.Catalog

namespace Talmud.DependentRations
open Catalog
set_option autoImplicit false

/-! MODEL the declarative reading of Mana's final words, as in
the English. Keep the two classes in Reuben's question separate. -/
inductive Member where | wife | dependent (i : Nat)
def answer (questioner : Person) (eligible : Member → Prop) :=
  questioner = «rebbi-reuben» ∧ eligible .wife ∧ ∀ i, ¬eligible (.dependent i)

theorem inheritance_fails (e : Member → Prop) (h : answer «rebbi-reuben» e) :
    ¬∀ i, e .wife → e (.dependent i) :=
  fun f => h.2.2 0 (f 0 h.2.1)

theorem only_wife (e : Member → Prop) (h : answer «rebbi-reuben» e) (m : Member) :
    e m ↔ m = .wife := by
  cases m with
  | wife => simp [h.2.1]
  | dependent i => simp [h.2.2 i]

theorem reverse_insufficient :
    ∃ e : Member → Prop, e .wife ∧ (∀ i, e (.dependent i) → e .wife) ∧
      ¬answer «rebbi-reuben» e := by
  exact ⟨fun _ => True,trivial,fun _ _ => trivial,fun h => h.2.2 0 trivial⟩

end Talmud.DependentRations
