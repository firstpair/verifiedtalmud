import VerifiedTalmud.Catalog
/-! Megillah 13b:2–5. SOURCE: Rachel passes the signs to Leah.
MODEL: a check observes answers, not who learned them first. Copying
is exact on the tested signs only. No assumption about how many signs
there were or whether the sisters agreed about other matters. -/
namespace Talmud.RachelSigns
open Catalog

def passes {Q A : Type} (test : Q → Prop) (answers : Person → Q → A)
    (setter candidate : Person) :=
  ∀ q, test q → answers candidate q=answers setter q

def share {Q A : Type} (test : Q → Prop) (answers : Person → Q → A)
    (fromPerson toPerson : Person) :=
  ∀ q, test q → answers toPerson q=answers fromPerson q

theorem transfer {Q A : Type} (test : Q → Prop) (a : Person → Q → A)
    (copy : share test a «rachel» «leah») :
    passes test a «jacob» «rachel» ↔ passes test a «jacob» «leah» := by
  exact ⟨fun h q t => (copy q t).trans (h q t),fun h q t => (copy q t).symm.trans (h q t)⟩

theorem necessary {Q A : Type} (t : Q → Prop) (a : Person → Q → A)
    (r : passes t a «jacob» «rachel») :
    passes t a «jacob» «leah» ↔ share t a «rachel» «leah» := by
  exact ⟨fun l q h => (l q h).trans (r q h).symm,fun c => (transfer t a c).mp r⟩

theorem noUnique {Q A : Type} (t : Q → Prop) (a : Person → Q → A)
    (r : passes t a «jacob» «rachel») (copy : share t a «rachel» «leah») :
    ¬∀ p, passes t a «jacob» p → p=«rachel» := by
  intro h
  exact (by decide : «leah» ≠ «rachel») (h _ ((transfer t a copy).mp r))

theorem extendedTest {Q A : Type} (t : Q → Prop) (a : Person → Q → A)
    (q : Q) (r : passes t a «jacob» «rachel») (copy : share t a «rachel» «leah») :
    passes (fun x => t x ∨ x=q) a «jacob» «leah» ↔ a «leah» q=a «jacob» q := by
  constructor
  · exact fun h => h q (Or.inr rfl)
  · rintro h x (hx|rfl)
    · exact (transfer t a copy).mp r x hx
    · exact h

end Talmud.RachelSigns
