import VerifiedTalmud.Catalog

namespace Talmud.RoyalDoubt
open Catalog

/- SOURCE: Horayot 9b:6–9.
MODELING: Keep the positive ruling in the definite case separate from the disputed provisional offering. Express the inference from textual silence with its required premise. -/

def report (via author : Person) (goat provisional : Prop) :=
  via = «rabbi-yochanan-b-napacha» ∧ author = Person.eliezer ∧ goat ∧ ¬ provisional

def analogy (via : Person) (goat provisional : Prop) :=
  via = «rav-sheshet» ∧ (goat → provisional)

theorem difficulty (g p : Prop)
    (h : report «rabbi-yochanan-b-napacha» Person.eliezer g p) :
    ¬ analogy «rav-sheshet» g p := by
  intro a
  exact h.2.2.2 (a.2 h.2.2.1)

def silence (p : Person) (broad exempt mentioned : Prop) :=
  p = «rav-pappa» ∧ (broad → ¬ exempt → mentioned) ∧ ¬ mentioned

theorem necessaryEscape (b e m : Prop) (s : silence «rav-pappa» b e m) (all : b) : e := by
  apply Classical.byContradiction
  intro h
  exact s.2.2 (s.2.1 all h)

theorem missingPremise :
    silence «rav-pappa» True True False ∧
    ¬ silence «rav-pappa» True False False := by
  simp [silence]

end Talmud.RoyalDoubt
